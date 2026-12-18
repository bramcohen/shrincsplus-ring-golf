import Uniform2754ChainWarmProofTraceSlice32B1Q0
import Uniform2754ChainWarmProofTraceSlice32B1Q1
import Uniform2754ChainWarmProofTraceSlice32B1Q2
import Uniform2754ChainWarmProofTraceSlice32B1Q3
import Uniform2754ChainWarmProofTraceSlice32B1Q4
import Uniform2754ChainWarmProofTraceSlice32B1Q5
import Uniform2754ChainWarmProofTraceSlice32B1Q6
import Uniform2754ChainWarmProofTraceSlice32B1Q7
import Uniform2754ChainWarmProofTraceSlice32B1Q8
import Uniform2754ChainWarmProofTraceSlice32B1Q9
import Uniform2754ChainWarmProofTraceSlice32B1Q10
import Uniform2754ChainWarmProofTraceSlice32B1Q11
import Uniform2754ChainWarmProofTraceSlice32B1Q12
import Uniform2754ChainWarmProofTraceSlice32B1Q13
import Uniform2754ChainWarmProofTraceSlice32B1Q14
import Uniform2754ChainWarmProofTraceSlice32B1Q15
import Uniform2754ChainWarmProofTraceSlice32B1Q16
import Uniform2754ChainWarmProofTraceSlice32B1Q17
import Uniform2754ChainWarmProofTraceSlice32B1Q18
import Uniform2754ChainWarmProofTraceSlice32B1Q19
import Uniform2754ChainWarmProofTraceSlice32B1Q20
import Uniform2754ChainWarmProofTraceSlice32B1Q21
import Uniform2754ChainWarmProofTraceSlice32B1Q22
import Uniform2754ChainWarmProofTraceSlice32B1Q23
import Uniform2754ChainWarmProofTraceSlice32B1Q24
import Uniform2754ChainWarmProofTraceSlice32B1Q25
import Uniform2754ChainWarmProofTraceSlice32B1Q26
import Uniform2754ChainWarmProofTraceSlice32B1Q27
import Uniform2754ChainWarmProofTraceSlice32B1Q28
namespace WarmCore.Cube32B1
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def data : Cube := (put 28 Slice32B1Q28.sheet (put 27 Slice32B1Q27.sheet (put 26 Slice32B1Q26.sheet (put 25 Slice32B1Q25.sheet (put 24 Slice32B1Q24.sheet (put 23 Slice32B1Q23.sheet (put 22 Slice32B1Q22.sheet (put 21 Slice32B1Q21.sheet (put 20 Slice32B1Q20.sheet (put 19 Slice32B1Q19.sheet (put 18 Slice32B1Q18.sheet (put 17 Slice32B1Q17.sheet (put 16 Slice32B1Q16.sheet (put 15 Slice32B1Q15.sheet (put 14 Slice32B1Q14.sheet (put 13 Slice32B1Q13.sheet (put 12 Slice32B1Q12.sheet (put 11 Slice32B1Q11.sheet (put 10 Slice32B1Q10.sheet (put 9 Slice32B1Q9.sheet (put 8 Slice32B1Q8.sheet (put 7 Slice32B1Q7.sheet (put 6 Slice32B1Q6.sheet (put 5 Slice32B1Q5.sheet (put 4 Slice32B1Q4.sheet (put 3 Slice32B1Q3.sheet (put 2 Slice32B1Q2.sheet (put 1 Slice32B1Q1.sheet (put 0 Slice32B1Q0.sheet (fun _ _ _ => 0))))))))))))))))))))))))))))))
theorem valid : cubeOK (init book32_1_0 book32_1_2) data := by
  unfold cubeOK data
  exact (addOK Slice32B1Q28.bounds (addOK Slice32B1Q27.bounds (addOK Slice32B1Q26.bounds (addOK Slice32B1Q25.bounds (addOK Slice32B1Q24.bounds (addOK Slice32B1Q23.bounds (addOK Slice32B1Q22.bounds (addOK Slice32B1Q21.bounds (addOK Slice32B1Q20.bounds (addOK Slice32B1Q19.bounds (addOK Slice32B1Q18.bounds (addOK Slice32B1Q17.bounds (addOK Slice32B1Q16.bounds (addOK Slice32B1Q15.bounds (addOK Slice32B1Q14.bounds (addOK Slice32B1Q13.bounds (addOK Slice32B1Q12.bounds (addOK Slice32B1Q11.bounds (addOK Slice32B1Q10.bounds (addOK Slice32B1Q9.bounds (addOK Slice32B1Q8.bounds (addOK Slice32B1Q7.bounds (addOK Slice32B1Q6.bounds (addOK Slice32B1Q5.bounds (addOK Slice32B1Q4.bounds (addOK Slice32B1Q3.bounds (addOK Slice32B1Q2.bounds (addOK Slice32B1Q1.bounds (addOK Slice32B1Q0.bounds (nilOK _ _))))))))))))))))))))))))))))))
#print axioms valid
