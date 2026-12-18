import Alias29ContactsPairRankEval
import Alias29ContactsPairRankBits
import Alias29ContactsPairChannelEval
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11600

variable (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (R : ℕ)
def maximal (m : Masks.Mask) :=
  radix b * manualTerm u b k n v (fun _ => cap b+1) R m

theorem maximalEq (m : Masks.Mask) :
    freeCode u b k n (fromBits m) v R = maximal u b k n v R m := by
  rw [freeCode,manualEq _ _ _ _ _ _ _ _ (fun _ => le_rfl),fromBits,Equiv.apply_symm_apply]
  rfl
def recoverable (m d : Masks.Mask) :=
  if maximal u b k n v R m=0 then 0 else (rankEval u b k n v R m d).toNat

theorem recoverableEq (m d : Masks.Mask) :
    natCode u b k n (fromBits m) v (fromBits d) R = recoverable u b k n v R m d := by
  unfold recoverable
  split
  · rename_i h
    have z := single_le_sum (f:= fun w => natCode u b k n (fromBits m) v w R)
      (fun _ _ => Nat.zero_le _) (mem_univ (fromBits d))
    rw [natTotal,maximalEq,h] at z
    exact Nat.eq_zero_of_le_zero z
  rw [natCode,rankEvalEq,fromBits,fromBits,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def threeMasks (coarse i out : Bool) (a : Fin 3) :=
  trio (fun x y z =>
    let m : Masks.Mask := ![i,x,y,z]
    let d : Masks.Mask := ![x,y,z,out]
    let charge := fun t => if coarse then maximal u b k n t R m
      else recoverable u b k n t R m d
    simpleLine m (charge false) (charge true) a)

theorem threeMasksEq (coarse i out : Bool) (a : Fin 3) :
    channelEval u b k n coarse i out a R = threeMasks u b k n R coarse i out a := by
  let F := fun m d => lineItem m (evalAt u b k n m false d coarse R)
    (evalAt u b k n m true d coarse R) a
  apply Eq.trans (splitPending i out F)
  simp only [F,simpleLineEq,evalAt,maximalEq,recoverableEq,threeMasks]
#print axioms threeMasksEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
