import Alias29EndFull
import Uniform2754ChainOrderedProofNativeExtraBack0
import Uniform2754ChainOrderedProofNativeExtraBack3
import Uniform2754ChainOrderedProofNativeExtraBack6
import Uniform2754ChainOrderedProofNativeExtraBack9
import Uniform2754ChainOrderedProofNativeExtraBack12
import Uniform2754ChainOrderedProofNativeExtraBack15
import Uniform2754ChainOrderedProofNativeExtraBack18
import Uniform2754ChainOrderedProofNativeExtraBack21
import Uniform2754ChainOrderedProofNativeExtraBack24
import Uniform2754ChainOrderedProofNativeExtraBack27
namespace Alias29.FastEnd.Extra
set_option maxRecDepth 38000
set_option maxHeartbeats 650000000
set_option Elab.async false
def gridB : Nat → Memo
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | 7 => b7
  | 8 => b8
  | 9 => b9
  | 10 => b10
  | 11 => b11
  | 12 => b12
  | 13 => b13
  | 14 => b14
  | 15 => b15
  | 16 => b16
  | 17 => b17
  | 18 => b18
  | 19 => b19
  | 20 => b20
  | 21 => b21
  | 22 => b22
  | 23 => b23
  | 24 => b24
  | 25 => b25
  | 26 => b26
  | 27 => b27
  | 28 => b28
  | _ => b29
theorem gridBOk (i : Nat) : (gridB i).test (stageB book8 tailFn) = true := by
  unfold gridB
  split
  · exact certB0
  · exact certB1
  · exact certB2
  · exact certB3
  · exact certB4
  · exact certB5
  · exact certB6
  · exact certB7
  · exact certB8
  · exact certB9
  · exact certB10
  · exact certB11
  · exact certB12
  · exact certB13
  · exact certB14
  · exact certB15
  · exact certB16
  · exact certB17
  · exact certB18
  · exact certB19
  · exact certB20
  · exact certB21
  · exact certB22
  · exact certB23
  · exact certB24
  · exact certB25
  · exact certB26
  · exact certB27
  · exact certB28
  · exact certB29
def readB : Function3 := fun d i l =>
  if i+l=29 then (gridB i).use (stageB book8 tailFn) d i l else previous d i l
theorem beq : readB = previous := by
  funext d i l
  unfold readB previous
  rw [(gridB i).sound _ (gridBOk i),memoB.sound _ memoBOk]
  simp
theorem swapOut (A B : Book) (ha : A.valid) (hb : B.valid) (T : Function3) :
    stageF A T = stageF B T := by
  have h : take A=take B := by
    funext k j d i
    simp only [take,Book.readEq _ _ _ A ha,Book.readEq _ _ _ B hb]
  funext z i l
  simp only [stageF,h]

end Alias29.FastEnd.Extra
