@out = internal constant [4 x i8] c"out\00"
@out0 = internal constant [5 x i8] c"out0\00"
@out1 = internal constant [5 x i8] c"out1\00"
@out2 = internal constant [5 x i8] c"out2\00"

define i64 @main() #0 {
entry:
  call void @__quantum__rt__initialize(ptr null)
  br label %start

start:
  call void @__quantum__qis__h__body(ptr null)
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  %first = call i1 @__quantum__rt__read_result(ptr null)
  br i1 %first, label %flip, label %phase

flip:
  call void @__quantum__qis__x__body(ptr inttoptr (i64 1 to ptr))
  br label %again

phase:
  call void @__quantum__qis__z__body(ptr inttoptr (i64 1 to ptr))
  br label %again

again:
  call void @__quantum__qis__reset__body(ptr null)
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  %second = call i1 @__quantum__rt__read_result(ptr null)
  br i1 %second, label %flip_again, label %finish

flip_again:
  call void @__quantum__qis__x__body(ptr inttoptr (i64 1 to ptr))
  br label %finish

finish:
  call void @__quantum__qis__mz__body(ptr inttoptr (i64 1 to ptr), ptr inttoptr (i64 1 to ptr))
  br label %output

output:
  call void @__quantum__rt__array_record_output(i64 3, ptr @out)
  call void @__quantum__rt__result_record_output(ptr inttoptr (i64 1 to ptr), ptr @out0)
  call void @__quantum__rt__result_record_output(ptr null, ptr @out1)
  call void @__quantum__rt__result_record_output(ptr inttoptr (i64 1 to ptr), ptr @out2)
  ret i64 0
}

declare void @__quantum__rt__initialize(ptr)
declare void @__quantum__qis__h__body(ptr)
declare void @__quantum__qis__x__body(ptr)
declare void @__quantum__qis__z__body(ptr)
declare void @__quantum__qis__reset__body(ptr)
declare void @__quantum__qis__mz__body(ptr, ptr writeonly) #1
declare i1 @__quantum__rt__read_result(ptr readonly)
declare void @__quantum__rt__array_record_output(i64, ptr)
declare void @__quantum__rt__result_record_output(ptr, ptr)

attributes #0 = { "entry_point" "qir_profiles"="adaptive_profile" "output_labeling_schema"="llvqm" "required_num_qubits"="2" "required_num_results"="2" }
attributes #1 = { "irreversible" }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5}
!0 = !{i32 1, !"qir_major_version", i32 2}
!1 = !{i32 7, !"qir_minor_version", i32 0}
!2 = !{i32 1, !"dynamic_qubit_management", i1 false}
!3 = !{i32 1, !"dynamic_result_management", i1 false}
!4 = !{i32 1, !"backwards_branching", i2 0}
!5 = !{i32 1, !"multiple_return_points", i1 false}
