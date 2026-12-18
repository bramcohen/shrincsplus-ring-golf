import Uniform2754ChainRadiusProofJointShiftPackedMode
import Uniform2754ChainRadiusProofJointShiftGuard
import Alias29ContactsPairGatherCapEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

theorem modeLimit (u b d : ℕ) (h : PairLite.radiusCheck u b d = true)
    (k e l : ℕ) (hp : k+e+l≤28) (hd : e+l≤d) (i : Bool) :
    PairLite.limit u b k e l i < 2^512 := by
  unfold PairLite.radiusCheck at h
  have t := upOk (upOk (upOk h (by omega : k≤28))
    (by omega : e ≤ min d (28-k))) (by omega : l ≤ min d (28-k)-e)
  simp only [decide_eq_true_eq] at t
  cases i;exact t.2;exact t.1

theorem modeUpper (m : Mask) (p t : ℕ) (a : Fin 4) :
    portion m p t (fun v => if v=a.val then 1 else 0) ≤ 8*(p+t) := by
  fin_cases a <;> simp [portion] <;> split <;> omega

variable (u b k e l : ℕ) (i seen out : Bool) (tag : Fin 4)
theorem channelModeLimit :
    modeEval u b k (lanes e l) i seen out tag 1 ≤ PairLite.limit u b k e l i := by
  let n := lanes e l
  let G := fun m (_ : Mask) => 8*(freeCode u b k n m false 1+freeCode u b k n m true 1)
  have y (m d : Mask) (v : Bool) : natCode u b k n m v d 1 ≤ freeCode u b k n m v 1 := by
    rw [←natTotal];exact single_le_sum (f:=fun w => natCode u b k n m v w 1) (fun _ _ => Nat.zero_le _) (mem_univ d)
  apply le_trans (b:=∑ d : Mask, if pending d=out then G (needMask i d) d else 0)
  · simp only [modeEval,ite_and]
    apply sum_le_sum
    intro d _
    split
    · split
      · exact (modeUpper (needMask i d) _ _ tag).trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add (y (needMask i d) d false) (y (needMask i d) d true)))
      exact Nat.zero_le _
    exact le_rfl
  apply le_of_eq
  rw [splitPending]
  have f (p q s t : Bool) : (fun j : Fin 4 =>
      if j.val=0 then p else if j.val=1 then q else if j.val=2 then s else t) =
      (![p,q,s,t]:Masks.Mask) := by funext j;fin_cases j <;> rfl
  have g (v : Bool) (m : Masks.Mask) :
      freeCode u b k n (fromBits m) v 1 = PairLite.freeAt u b k n v 1 m := by
    simpa only [fromBits,Equiv.apply_symm_apply] using (freeAtEq u b k n v 1 (fromBits m)).symm
  simp only [G,g,PairLite.limit,trio,f]
  rfl

#print axioms channelModeLimit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
