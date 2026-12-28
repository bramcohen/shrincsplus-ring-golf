import LateDirectTermRows
import LateDirectMass
import LateDirectBankBridge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Finset Ending _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 16000

def Correct (r : Bank.TermRows.Digit) (f : ℕ) :=
  ∀ i o k e l (s : Fin 29), k+e+l < 9 → s.val ≤ k+e+l →
    r i o k e l s.val = sliced f k i e l o s

theorem last_correct : Correct Bank.TermRows.last 3 := by
  intro i o k e l s h hs
  have v (t : Fin 3) :
      Bank.digit 5 k e l i true t.val s.val = fetch 16 8 e l (28-(e+l)) i true t k s.val := by
    exact (Bank.digit_eq (i:=i) (o:=true) (k:=k) (e:=e) (l:=l) (u:=16) (b:=8) t (Or.inl rfl) (Or.inr ⟨by decide,by omega⟩) hs).trans
      (Direct.rate_fetch t (by omega) hs)
  rw [sliced,if_pos (by omega)]
  change Bank.TermRows.last i o k e l s.val = fourth k i o e l s.val
  rw [fourth,if_pos hs]
  cases o
  · exact congrArg₂ (· + ·) (v 0) (congrArg (2 * ·) (v 1))
  exact v 2
  all_goals omega

variable {F P : Bank.Table} {f k e l d : ℕ} {r : Bank.TermRows.Digit} {i : Bool}

theorem term_fine (hf : f < 4) (hr : Correct r f)
    (ok : Bank.TermRows.test F P r f i (e+l) = true)
    (hk : k < 4) (h : k+e+l < 9) (o : Bool) (s : Fin 29) :
    sliced f k i e l o s ≤ readFine F (6+f) k i e l o s := by
  by_cases hs : s.val ≤ k+e+l
  · rw [← hr i o k e l s h hs]
    unfold Bank.TermRows.test at ok
    have pair := Bank.every_ok ok k (by omega)
    rw [Bool.and_eq_true] at pair
    have z := pair.1
    rw [decide_eq_false (by omega : ¬ 4 ≤ k),Bool.false_or] at z
    have p := Bank.every_ok z e (by omega)
    rw [Nat.add_sub_cancel_left, Bool.and_eq_true] at p
    cases o
    · exact Bank.checked p.2 _ (by omega)
    exact Bank.checked p.1 _ (by omega)
  rw [sliced_zero hf i o s (by omega)]
  exact Nat.zero_le _

theorem term_pool (hf : f < 4) (hr : Correct r f)
    (ok : Bank.TermRows.test F P r f i d = true) (h : k+d < 9) (s : Fin 29) :
    column (sliced f k i) d s ≤ readPool P (6+f) k i d s := by
  by_cases hs : s.val ≤ k+d
  · unfold Bank.TermRows.test at ok
    have pair := Bank.every_ok ok k (by omega)
    rw [Bool.and_eq_true] at pair
    have z := pair.2
    rw [readPool,charge,if_neg (by omega)]
    refine le_trans (le_of_eq ?_) (Bank.checked z s.val (by omega))
    have eq (g : ℕ → ℕ) : Bank.TermRows.total g = total g := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih => rw [Bank.TermRows.total,total,ih]
    rw [Bank.TermRows.merged,eq,total_eq,column]
    refine sum_congr rfl fun j hj => ?_
    have jd := mem_range.mp hj
    rw [Fintype.sum_bool,hr i true k j (d-j) s (by omega) (by omega),
      hr i false k j (d-j) s (by omega) (by omega)]
  rw [column_zero hf i s (by omega)]
  exact Nat.zero_le _

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
