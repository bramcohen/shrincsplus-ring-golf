import Uniform2754ChainOrderedProofNativeExtraOut0
import Uniform2754ChainOrderedProofNativeExtraOut6
import Uniform2754ChainOrderedProofNativeExtraOut12
import Uniform2754ChainOrderedProofNativeExtraOut18
import Uniform2754ChainOrderedProofNativeExtraOut24
namespace Alias29.FastEnd.Extra
set_option maxRecDepth 38000
set_option maxHeartbeats 650000000
set_option Elab.async false
def gridF : Memo := (.fork 15360 (.fork 7168 (.fork 3072 (.fork 1024 r0
(.fork 2048 r1
r2))
(.fork 5120 (.fork 4096 r3
r4)
(.fork 6144 r5
r6)))
(.fork 11264 (.fork 9216 (.fork 8192 r7
r8)
(.fork 10240 r9
r10))
(.fork 13312 (.fork 12288 r11
r12)
(.fork 14336 r13
r14))))
(.fork 22528 (.fork 18432 (.fork 16384 r15
(.fork 17408 r16
r17))
(.fork 20480 (.fork 19456 r18
r19)
(.fork 21504 r20
r21)))
(.fork 26624 (.fork 24576 (.fork 23552 r22
r23)
(.fork 25600 r24
r25))
(.fork 28672 (.fork 27648 r26
r27)
(.fork 29696 r28
r29)))))
theorem gridFOk : gridF.test (stageF book8 previous) = true :=
  (mergeMemo _ _ 15360 (mergeMemo _ _ 7168 (mergeMemo _ _ 3072 (mergeMemo _ _ 1024 certF0
(mergeMemo _ _ 2048 certF1
certF2))
(mergeMemo _ _ 5120 (mergeMemo _ _ 4096 certF3
certF4)
(mergeMemo _ _ 6144 certF5
certF6)))
(mergeMemo _ _ 11264 (mergeMemo _ _ 9216 (mergeMemo _ _ 8192 certF7
certF8)
(mergeMemo _ _ 10240 certF9
certF10))
(mergeMemo _ _ 13312 (mergeMemo _ _ 12288 certF11
certF12)
(mergeMemo _ _ 14336 certF13
certF14))))
(mergeMemo _ _ 22528 (mergeMemo _ _ 18432 (mergeMemo _ _ 16384 certF15
(mergeMemo _ _ 17408 certF16
certF17))
(mergeMemo _ _ 20480 (mergeMemo _ _ 19456 certF18
certF19)
(mergeMemo _ _ 21504 certF20
certF21)))
(mergeMemo _ _ 26624 (mergeMemo _ _ 24576 (mergeMemo _ _ 23552 certF22
certF23)
(mergeMemo _ _ 25600 certF24
certF25))
(mergeMemo _ _ 28672 (mergeMemo _ _ 27648 certF26
certF27)
(mergeMemo _ _ 29696 certF28
certF29)))))
def result (i l : Nat) := if i+l=29 then gridF.use (stageF book8 previous) i l 0 else result8 i l
theorem resultEq (i l : Nat) : result i l = result8 i l := by
  unfold result result8
  rw [gridF.sound _ gridFOk,results.sound _ resultsOk]
  simp
#print axioms resultEq

end Alias29.FastEnd.Extra
