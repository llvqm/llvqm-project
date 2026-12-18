@out = internal constant [4 x i8] c"out\00"
@out1 = internal constant [5 x i8] c"out1\00"
@out0 = internal constant [5 x i8] c"out0\00"

define i64 @main() #0 {
entry:
  call void @__quantum__rt__initialize(ptr null)
  br label %b2
b2:
  call void @__quantum__qis__h__body(ptr null)
  call void @__quantum__qis__mz__body(ptr null, ptr null)
  %m2 = call i1 @__quantum__rt__read_result(ptr null)
  br i1 %m2, label %b0, label %b1
b1:
  call void @__quantum__rt__array_record_output(i64 1, ptr @out)
  call void @__quantum__rt__result_record_output(ptr null, ptr @out1)
  br label %exit
b0:
  call void @__quantum__qis__x__body(ptr inttoptr (i64 1 to ptr))
  call void @__quantum__rt__array_record_output(i64 1, ptr @out)
  call void @__quantum__rt__result_record_output(ptr null, ptr @out0)
  br label %exit
exit:
  ret i64 0
}

declare void @__quantum__rt__initialize(ptr)
declare void @__quantum__qis__h__body(ptr)
declare void @__quantum__qis__mz__body(ptr, ptr) #1
declare i1 @__quantum__rt__read_result(ptr)
declare void @__quantum__rt__array_record_output(i64, ptr)
declare void @__quantum__rt__result_record_output(ptr, ptr)
declare void @__quantum__qis__x__body(ptr)

attributes #0 = { "entry_point" "qir_profiles"="adaptive_profile" "output_labeling_schema"="llvqm" "required_num_qubits"="2" "required_num_results"="1" }
attributes #1 = { "irreversible" }
!llvm.module.flags = !{!0, !1, !2, !3, !4, !5}
!0 = !{i32 1, !"qir_major_version", i32 2}
!1 = !{i32 7, !"qir_minor_version", i32 0}
!2 = !{i32 1, !"dynamic_qubit_management", i1 false}
!3 = !{i32 1, !"dynamic_result_management", i1 false}
!4 = !{i32 1, !"backwards_branching", i2 0}
!5 = !{i32 1, !"multiple_return_points", i1 false}
