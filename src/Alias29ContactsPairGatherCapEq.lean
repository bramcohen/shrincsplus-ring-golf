import Alias29ContactsPairGatherRead
import Alias29ContactsPairGatherCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11400

theorem upOk {f : ℕ → Bool} {k : ℕ} (h : PairLite.allUp f k=true)
    {m : ℕ} (z : m≤k) : f m=true := by
  induction k with
  | zero => simpa [PairLite.allUp,Nat.eq_zero_of_le_zero z] using h
  | succ k ih =>
    rw [PairLite.allUp,Bool.and_eq_true] at h
    rcases z.eq_or_lt with e|e
    · rw [e];exact h.2
    exact ih h.1 (Nat.le_of_lt_succ e)

theorem smallAt (u b : ℕ) (h : PairLite.small u b=true) (k e l : ℕ)
    (p : k+e+l≤6) (i : Bool) : PairLite.limit u b k e l i < 2^160 := by
  rw [PairLite.small] at h
  have t := upOk (upOk (upOk h (by omega : k≤6)) (by omega : e≤6-k)) (by omega : l≤6-k-e)
  simp only [decide_eq_true_eq] at t
  cases i;exact t.2;exact t.1

theorem lineUpper (m : Mask) (p t : ℕ) (a : Fin 3) :
    lineItem m p t a ≤ 8*(p+t) := by unfold lineItem;split_ifs <;> omega

variable (u b k e l : ℕ) (i out : Bool) (tag : Fin 3)
theorem channelLimit :
    channelEval u b k (lanes e l) false i out tag 1 ≤ PairLite.limit u b k e l i := by
  let n := lanes e l
  let F := fun m d => lineItem m (natCode u b k n m false d 1)
    (natCode u b k n m true d 1) tag
  let G := fun m (_ : Mask) => 8*(freeCode u b k n m false 1+freeCode u b k n m true 1)
  have y (m d : Mask) (v : Bool) : natCode u b k n m v d 1 ≤ freeCode u b k n m v 1 := by
    rw [←natTotal];exact single_le_sum (f:=fun w => natCode u b k n m v w 1) (fun _ _ => Nat.zero_le _) (mem_univ d)
  apply le_trans (b:=∑ d : Mask, if pending d=out then G (needMask i d) d else 0)
  · change (∑ d : Mask, if pending d=out then F (needMask i d) d else 0) ≤ _
    apply sum_le_sum
    intro d _
    split
    · exact (lineUpper (needMask i d) _ _ tag).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add (y (needMask i d) d false) (y (needMask i d) d true)))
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
#print axioms channelLimit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
