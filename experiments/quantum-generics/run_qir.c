/* Native host for the checked qJIT Base Profile subset and Nat regression. */
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/IRReader.h>
#include <llvm-c/LLJIT.h>
#include <llvm-c/Target.h>

enum { MAX_QUBITS = 8, MAX_RESULTS = 8, MAX_OUTPUTS = 64, MAX_GATES = 4096 };
static size_t width, results, expected_outputs, basis_size, output_size;
static double amplitudes[1u << MAX_QUBITS], sample;
static char measured[MAX_RESULTS], output[MAX_OUTPUTS + 1];

_Noreturn static void fail(const char *message) {
    fprintf(stderr, "%s\n", message);
    exit(1);
}

static size_t slot(const void *handle, size_t limit) {
    uintptr_t i = (uintptr_t)handle;
    if (i >= limit) fail("QIR handle outside the static allocation");
    return i;
}

static void initialize(const void *environment) {
    if (environment) fail("unexpected QIR environment");
    amplitudes[0] = 1;
    for (size_t i = 1; i < basis_size; ++i) amplitudes[i] = 0;
    for (size_t i = 0; i < results; ++i) measured[i] = '\0';
    output_size = 0;
}

static void hadamard(const void *wire) {
    size_t bit = (size_t)1 << slot(wire, width);
    for (size_t lo = 0; lo < basis_size; ++lo) {
        if (lo & bit) continue;
        size_t hi = lo | bit;
        double a = amplitudes[lo], b = amplitudes[hi];
        amplitudes[lo] = (a + b) / sqrt(2);
        amplitudes[hi] = (a - b) / sqrt(2);
    }
}

static void flip(size_t target, size_t control_mask) {
    size_t bit = (size_t)1 << target;
    for (size_t lo = 0; lo < basis_size; ++lo) {
        if ((lo & bit) || (lo & control_mask) != control_mask) continue;
        size_t hi = lo | bit;
        double a = amplitudes[lo];
        amplitudes[lo] = amplitudes[hi];
        amplitudes[hi] = a;
    }
}

static void pauli_x(const void *wire) { flip(slot(wire, width), 0); }

static void pauli_z(const void *wire) {
    size_t bit = (size_t)1 << slot(wire, width);
    for (size_t i = 0; i < basis_size; ++i)
        if (i & bit) amplitudes[i] = -amplitudes[i];
}

static void cnot(const void *control, const void *target) {
    if (control == target) fail("CX control and target must differ");
    flip(slot(target, width), (size_t)1 << slot(control, width));
}

static void measure(const void *wire, const void *result) {
    size_t bit = (size_t)1 << slot(wire, width), r = slot(result, results);
    double p[2] = {0, 0};
    for (size_t i = 0; i < basis_size; ++i)
        p[(i & bit) != 0] += amplitudes[i] * amplitudes[i];
    bool one = sample * (p[0] + p[1]) < p[1];
    if (p[one] <= 0 || measured[r]) fail("invalid terminal measurement");
    double norm = sqrt(p[one]);
    for (size_t i = 0; i < basis_size; ++i)
        amplitudes[i] = ((i & bit) != 0) == one ? amplitudes[i] / norm : 0;
    measured[r] = one ? '1' : '0';
}

static void record_array(int64_t count, const void *label) {
    if (count != (int64_t)expected_outputs || !label) fail("unexpected QIR output array");
}

static void record_result(const void *result, const void *label) {
    char bit = measured[slot(result, results)];
    if (!label || !bit || output_size >= expected_outputs) fail("unexpected QIR output bit");
    output[output_size++] = bit;
}

static void checked(LLVMErrorRef error) {
    if (!error) return;
    char *message = LLVMGetErrorMessage(error);
    fprintf(stderr, "ORC: %s\n", message);
    LLVMDisposeErrorMessage(message);
    exit(1);
}

static void define_runtime(LLVMOrcLLJITRef jit, LLVMOrcJITDylibRef dylib) {
#define BIND(name, function) \
    {LLVMOrcLLJITMangleAndIntern(jit, name), \
     {(uintptr_t)&function, {LLVMJITSymbolGenericFlagsExported | LLVMJITSymbolGenericFlagsCallable, 0}}}
    LLVMOrcCSymbolMapPair symbols[] = {
        BIND("__quantum__rt__initialize", initialize),
        BIND("__quantum__qis__h__body", hadamard),
        BIND("__quantum__qis__cnot__body", cnot),
        BIND("__quantum__qis__x__body", pauli_x),
        BIND("__quantum__qis__z__body", pauli_z),
        BIND("__quantum__qis__mz__body", measure),
        BIND("__quantum__rt__array_record_output", record_array),
        BIND("__quantum__rt__result_record_output", record_result),
    };
#undef BIND
    LLVMOrcMaterializationUnitRef unit = LLVMOrcAbsoluteSymbols(symbols, sizeof symbols / sizeof symbols[0]);
    LLVMErrorRef error = LLVMOrcJITDylibDefine(dylib, unit);
    if (error) LLVMOrcDisposeMaterializationUnit(unit);
    checked(error);
}

typedef int64_t (*Entry)(void);

static bool declares_count(LLVMValueRef function, const char *key, size_t count) {
    LLVMAttributeRef attr = LLVMGetStringAttributeAtIndex(function, LLVMAttributeFunctionIndex,
                                                          key, (unsigned)strlen(key));
    if (!attr) return false;
    unsigned size;
    const char *value = LLVMGetStringAttributeValue(attr, &size);
    char expected[32];
    int length = snprintf(expected, sizeof expected, "%zu", count);
    return length > 0 && (size_t)length < sizeof expected && size == (unsigned)length &&
           memcmp(value, expected, size) == 0;
}

/* Check the native ABI and the straight-line instruction subset before
 * submitting any module to ORC. The Lean launcher checks LLQ provenance. */
enum Op { INIT, H, X, Z, CX, MZ, ARRAY, RESULT, UNKNOWN };
static const struct {
    const char *name;
    unsigned arity;
} operations[] = {
    [INIT] = {"__quantum__rt__initialize", 1},
    [H] = {"__quantum__qis__h__body", 1},
    [X] = {"__quantum__qis__x__body", 1},
    [Z] = {"__quantum__qis__z__body", 1},
    [CX] = {"__quantum__qis__cnot__body", 2},
    [MZ] = {"__quantum__qis__mz__body", 2},
    [ARRAY] = {"__quantum__rt__array_record_output", 2},
    [RESULT] = {"__quantum__rt__result_record_output", 2},
};

static enum Op operation(LLVMValueRef callee) {
    if (!LLVMIsAFunction(callee)) return UNKNOWN;
    size_t length;
    const char *name = LLVMGetValueName2(callee, &length);
    for (enum Op i = INIT; i < UNKNOWN; ++i)
        if (strlen(operations[i].name) == length && !memcmp(name, operations[i].name, length))
            return i;
    return UNKNOWN;
}

static LLVMTypeRef operation_type(LLVMContextRef context, enum Op op) {
    LLVMTypeRef ptr = LLVMPointerTypeInContext(context, 0);
    LLVMTypeRef args[2] = {op == ARRAY ? LLVMInt64TypeInContext(context) : ptr, ptr};
    return LLVMFunctionType(LLVMVoidTypeInContext(context), args, operations[op].arity, false);
}

static size_t static_slot(LLVMValueRef arg, size_t limit) {
    if (LLVMIsAConstantPointerNull(arg) && limit) return 0;
    if (LLVMIsAConstantExpr(arg) && LLVMGetConstOpcode(arg) == LLVMIntToPtr) {
        LLVMValueRef index = LLVMGetOperand(arg, 0);
        if (LLVMIsAConstantInt(index) && LLVMGetIntTypeWidth(LLVMTypeOf(index)) == 64) {
            uint64_t value = LLVMConstIntGetZExtValue(index);
            if (value < limit) return (size_t)value;
        }
    }
    fail("QIR call has an invalid static handle");
}

static void check_body(LLVMContextRef context, LLVMValueRef main) {
    unsigned stage = 0;
    size_t initializations = 0, gates = 0, measurements = 0, groups = 0, leaves = 0;
    bool measured_wires[MAX_QUBITS] = {false}, written[MAX_RESULTS] = {false};
    for (LLVMBasicBlockRef block = LLVMGetFirstBasicBlock(main); block;
         block = LLVMGetNextBasicBlock(block), ++stage) {
        LLVMValueRef terminator = LLVMGetBasicBlockTerminator(block);
        if (!terminator || stage > 3) fail("expected four Base Profile blocks");
        if (stage < 3) {
            if (LLVMGetInstructionOpcode(terminator) != LLVMUncondBr ||
                LLVMGetSuccessor(terminator, 0) != LLVMGetNextBasicBlock(block))
                fail("expected a forward branch to the next QIR block");
        } else {
            if (LLVMGetInstructionOpcode(terminator) != LLVMRet || LLVMGetNumOperands(terminator) != 1)
                fail("expected a QIR return");
            LLVMValueRef status = LLVMGetOperand(terminator, 0);
            if (!LLVMIsAConstantInt(status) || LLVMConstIntGetZExtValue(status) != 0)
                fail("expected QIR success return");
        }

        for (LLVMValueRef inst = LLVMGetFirstInstruction(block); inst != terminator;
             inst = LLVMGetNextInstruction(inst)) {
            if (LLVMGetInstructionOpcode(inst) != LLVMCall || LLVMGetInstructionCallConv(inst) != LLVMCCallConv)
                fail("expected a direct QIR runtime call");
            enum Op op = operation(LLVMGetCalledValue(inst));
            if (op == UNKNOWN || LLVMGetCalledFunctionType(inst) != operation_type(context, op))
                fail("unsupported QIR runtime call or ABI");
            LLVMValueRef first = LLVMGetOperand(inst, 0);
            LLVMValueRef second = operations[op].arity == 2 ? LLVMGetOperand(inst, 1) : NULL;
            if (stage == 0 && op == INIT) {
                if (++initializations != 1 || !LLVMIsAConstantPointerNull(first)) fail("invalid QIR initialization");
            } else if (stage == 1 && H <= op && op <= CX) {
                if (++gates > MAX_GATES) fail("QIR gate limit exceeded");
                size_t wire = static_slot(first, width);
                if (op == CX && static_slot(second, width) == wire) fail("invalid CX operands");
            } else if (stage == 2 && op == MZ) {
                size_t wire = static_slot(first, width), result = static_slot(second, results);
                if (measured_wires[wire] || written[result]) fail("duplicate QIR measurement");
                measured_wires[wire] = written[result] = true;
                ++measurements;
            } else if (stage == 3 && op == ARRAY) {
                if (++groups != 1 || !LLVMIsAConstantInt(first) ||
                    LLVMConstIntGetZExtValue(first) != expected_outputs || !LLVMIsAGlobalVariable(second))
                    fail("invalid QIR output array");
            } else if (stage == 3 && op == RESULT) {
                if (!groups || ++leaves > expected_outputs ||
                    !written[static_slot(first, results)] || !LLVMIsAGlobalVariable(second))
                    fail("invalid QIR output leaf");
            } else {
                fail("QIR instruction outside its Base Profile block");
            }
        }
    }
    if (stage != 4 || initializations != 1 || measurements != results ||
        groups != 1 || leaves != expected_outputs)
        fail("incomplete QIR entry point or output");
}

static void check_module(LLVMContextRef context, LLVMModuleRef module, LLVMValueRef main) {
    size_t asm_length;
    (void)LLVMGetModuleInlineAsm(module, &asm_length);
    if (asm_length || LLVMGetFirstGlobalAlias(module) || LLVMGetFirstGlobalIFunc(module))
        fail("unexpected assembly or indirection in QIR");
    for (LLVMValueRef g = LLVMGetFirstGlobal(module); g; g = LLVMGetNextGlobal(g)) {
        LLVMValueRef initializer = LLVMGetInitializer(g);
        if (LLVMGetLinkage(g) != LLVMInternalLinkage || !LLVMIsGlobalConstant(g) ||
            !initializer || !LLVMIsAConstantDataArray(initializer))
            fail("expected a constant QIR output label");
    }
    for (LLVMValueRef f = LLVMGetFirstFunction(module); f; f = LLVMGetNextFunction(f)) {
        if (f == main) continue;
        enum Op op = operation(f);
        if (op == UNKNOWN || !LLVMIsDeclaration(f) || LLVMGetFunctionCallConv(f) != LLVMCCallConv ||
            LLVMGlobalGetValueType(f) != operation_type(context, op))
            fail("unsupported QIR declaration or ABI");
    }
    check_body(context, main);
}

static Entry compile(LLVMOrcLLJITRef jit, const char *path) {
    LLVMContextRef raw = LLVMContextCreate();
    LLVMOrcThreadSafeContextRef context = LLVMOrcCreateNewThreadSafeContextFromLLVMContext(raw);
    LLVMMemoryBufferRef bytes;
    LLVMModuleRef module;
    char *message = NULL;
    if (path ? LLVMCreateMemoryBufferWithContentsOfFile(path, &bytes, &message) :
               LLVMCreateMemoryBufferWithSTDIN(&bytes, &message)) fail(message);
    if (LLVMGetBufferSize(bytes) > (1u << 20)) fail("QIR input exceeds the native host byte limit");
    if (LLVMParseIRInContext(raw, bytes, &module, &message)) fail(message);
    const char *target = LLVMGetTarget(module), *layout = LLVMGetDataLayoutStr(module);
    if ((*target && strcmp(target, LLVMOrcLLJITGetTripleString(jit))) ||
        (*layout && strcmp(layout, LLVMOrcLLJITGetDataLayoutStr(jit))))
        fail("QIR target or data layout does not match the native ORC host");
    LLVMSetTarget(module, LLVMOrcLLJITGetTripleString(jit));
    LLVMSetDataLayout(module, LLVMOrcLLJITGetDataLayoutStr(jit));
    if (LLVMVerifyModule(module, LLVMReturnStatusAction, &message)) fail(message);
    LLVMDisposeMessage(message);

    LLVMValueRef main = LLVMGetNamedFunction(module, "main");
    LLVMTypeRef signature = LLVMFunctionType(LLVMInt64TypeInContext(raw), NULL, 0, false);
    if (!main || LLVMIsDeclaration(main) || LLVMGlobalGetValueType(main) != signature ||
        LLVMGetFunctionCallConv(main) != LLVMCCallConv) fail("expected a defined C ABI i64 @main()");
    if (!declares_count(main, "required_num_qubits", width) ||
        !declares_count(main, "required_num_results", results))
        fail("QIR resource counts disagree with the requested width");
    check_module(raw, module, main);

    LLVMOrcJITDylibRef dylib = LLVMOrcLLJITGetMainJITDylib(jit);
    define_runtime(jit, dylib);
    LLVMOrcThreadSafeModuleRef ts_module = LLVMOrcCreateNewThreadSafeModule(module, context);
    LLVMOrcDisposeThreadSafeContext(context);
    checked(LLVMOrcLLJITAddLLVMIRModule(jit, dylib, ts_module));
    LLVMOrcExecutorAddress address;
    checked(LLVMOrcLLJITLookup(jit, &address, "main"));
    if (!address) fail("ORC returned a null entry point");
    return (Entry)(uintptr_t)address;
}

static uint64_t number(const char *text, uint64_t limit, const char *message) {
    char *end;
    errno = 0;
    uintmax_t value = strtoumax(text, &end, 10);
    if (errno || *text < '0' || *text > '9' || *end || value > limit) fail(message);
    return (uint64_t)value;
}

int main(int argc, char **argv) {
    double samples[] = {0.25, 0.75};
    size_t sample_count = sizeof samples / sizeof samples[0];
    const char *path = NULL;
    if (argc == 6 && !strcmp(argv[1], "--checked")) {
        width = number(argv[2], MAX_QUBITS, "invalid QIR qubit allocation");
        results = number(argv[3], MAX_RESULTS, "invalid QIR result allocation");
        expected_outputs = number(argv[4], MAX_OUTPUTS, "invalid QIR public readout count");
        uint64_t bits = number(argv[5], UINT64_MAX, "invalid measurement sample encoding");
        memcpy(&samples[0], &bits, sizeof bits);
        if (!(samples[0] >= 0 && samples[0] < 1)) fail("measurement sample must be in [0, 1)");
        sample_count = 1;
    } else if (argc == 3) {
        width = number(argv[1], MAX_QUBITS, "N must be between 2 and 8");
        if (width < 2) fail("N must be between 2 and 8");
        results = expected_outputs = width;
        path = argv[2];
    } else {
        fail("expected a checked launch request or the Nat regression arguments");
    }
    if (!width) fail("at least one qubit is required");
    basis_size = (size_t)1 << width;

    if (LLVMInitializeNativeTarget() || LLVMInitializeNativeAsmPrinter())
        fail("LLVM could not initialize the native target");
    LLVMOrcLLJITRef jit;
    checked(LLVMOrcCreateLLJIT(&jit, NULL));
    Entry run = compile(jit, path);

    for (size_t i = 0; i < sample_count; ++i) {
        sample = samples[i];
        if (run() || output_size != expected_outputs) fail("invalid QIR execution result");
        output[output_size] = '\0';
        puts(output);
    }
    fprintf(stderr, "ORC target %s; data layout %s\n",
            LLVMOrcLLJITGetTripleString(jit), LLVMOrcLLJITGetDataLayoutStr(jit));
    checked(LLVMOrcDisposeLLJIT(jit));
    fprintf(stderr, "N=%zu: LLVM verified, ORC compiled and invoked\n", width);
    return 0;
}
