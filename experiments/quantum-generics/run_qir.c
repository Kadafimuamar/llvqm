/* Minimal QIR runtime for this experiment's H, CX, X and terminal readout. */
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

enum { MAX_QUBITS = 8 };
static size_t width, basis_size, output_size;
static double amplitudes[1u << MAX_QUBITS], sample;
static char measured[MAX_QUBITS], output[MAX_QUBITS + 1];

_Noreturn static void fail(const char *message) {
    fprintf(stderr, "%s\n", message);
    exit(1);
}

static size_t slot(const void *handle) {
    uintptr_t i = (uintptr_t)handle;
    if (i >= width) fail("QIR handle outside the static allocation");
    return i;
}

static void initialize(const void *environment) {
    if (environment) fail("unexpected QIR environment");
    amplitudes[0] = 1;
    for (size_t i = 1; i < basis_size; ++i) amplitudes[i] = 0;
    for (size_t i = 0; i < width; ++i) measured[i] = '\0';
    output_size = 0;
}

static void hadamard(const void *wire) {
    size_t bit = (size_t)1 << slot(wire);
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

static void pauli_x(const void *wire) { flip(slot(wire), 0); }

static void cnot(const void *control, const void *target) {
    if (control == target) fail("CX control and target must differ");
    flip(slot(target), (size_t)1 << slot(control));
}

static void measure(const void *wire, const void *result) {
    size_t bit = (size_t)1 << slot(wire), r = slot(result);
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
    if (count != (int64_t)width || !label) fail("unexpected QIR output array");
}

static void record_result(const void *result, const void *label) {
    char bit = measured[slot(result)];
    if (!label || !bit || output_size >= width) fail("unexpected QIR output bit");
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

static bool declares_width(LLVMValueRef function, const char *key) {
    LLVMAttributeRef attr = LLVMGetStringAttributeAtIndex(function, LLVMAttributeFunctionIndex,
                                                          key, (unsigned)strlen(key));
    if (!attr) return false;
    unsigned size;
    const char *value = LLVMGetStringAttributeValue(attr, &size);
    char expected[32];
    int length = snprintf(expected, sizeof expected, "%zu", width);
    return length > 0 && (size_t)length < sizeof expected && size == (unsigned)length &&
           memcmp(value, expected, size) == 0;
}

static Entry compile(LLVMOrcLLJITRef jit, const char *path) {
    LLVMContextRef raw = LLVMContextCreate();
    LLVMOrcThreadSafeContextRef context = LLVMOrcCreateNewThreadSafeContextFromLLVMContext(raw);
    LLVMMemoryBufferRef bytes;
    LLVMModuleRef module;
    char *message = NULL;
    if (LLVMCreateMemoryBufferWithContentsOfFile(path, &bytes, &message) ||
        LLVMParseIRInContext(raw, bytes, &module, &message)) fail(message);
    LLVMSetTarget(module, LLVMOrcLLJITGetTripleString(jit));
    LLVMSetDataLayout(module, LLVMOrcLLJITGetDataLayoutStr(jit));
    if (LLVMVerifyModule(module, LLVMReturnStatusAction, &message)) fail(message);
    LLVMDisposeMessage(message);

    LLVMValueRef main = LLVMGetNamedFunction(module, "main");
    LLVMTypeRef signature = LLVMFunctionType(LLVMInt64TypeInContext(raw), NULL, 0, false);
    if (!main || LLVMIsDeclaration(main) || LLVMGlobalGetValueType(main) != signature ||
        LLVMGetFunctionCallConv(main) != LLVMCCallConv) fail("expected a defined C ABI i64 @main()");
    if (!declares_width(main, "required_num_qubits") || !declares_width(main, "required_num_results"))
        fail("QIR resource counts disagree with the requested width");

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

int main(int argc, char **argv) {
    if (argc != 3) fail("expected N and the path to generated QIR");
    char *end;
    long n = strtol(argv[1], &end, 10);
    if (*end || n < 2 || n > MAX_QUBITS) fail("N must be between 2 and 8");
    width = (size_t)n;
    basis_size = (size_t)1 << width;

    if (LLVMInitializeNativeTarget() || LLVMInitializeNativeAsmPrinter())
        fail("LLVM could not initialize the native target");
    LLVMOrcLLJITRef jit;
    checked(LLVMOrcCreateLLJIT(&jit, NULL));
    Entry run = compile(jit, argv[2]);
    fprintf(stderr, "N=%zu: LLVM verified and ORC compiled\n", width);

    const double samples[] = {0.25, 0.75};
    for (size_t i = 0; i < sizeof samples / sizeof samples[0]; ++i) {
        sample = samples[i];
        if (run() || output_size != width) fail("invalid QIR execution result");
        output[output_size] = '\0';
        puts(output);
    }
    checked(LLVMOrcDisposeLLJIT(jit));
    return 0;
}
