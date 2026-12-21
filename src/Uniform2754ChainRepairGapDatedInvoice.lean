import Uniform2754ChainRepairGapDatedPlan
import Uniform2754ChainRepairGapPoolLedger

/-! Reduce the row budget to 26 independent line certificates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Finset RepairTotal.Dated
noncomputable section

def datePrice (k : Fin 3) (n j : ℕ) : ℚ :=
  (((book k.val n)[j]?.getD 0 : ℕ) : ℚ) / 2^20

private theorem take_le_book (a : List ℕ) (m : ℕ) :
    (∑ j ∈ range m, a[j]?.getD 0) ≤ a.sum := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    cases a with
    | nil => simp
    | cons x xs =>
      simpa [add_comm] using Nat.add_le_add_right (ih xs) x

theorem datedInvoice (k : Fin 3) (n : ℕ)
    (lines : ∀ j, j < 26 → lengthLine k n j (datePrice k n j) ∨
      pooledLine k n j (datePrice k n j)) :
    sharedInvoice k n (RepairTotal.Dated.plan k n) := by
  refine ⟨datePrice k n, lines, ?_⟩
  calc
    _ ≤ ∑ j : Fin 44, datePrice k n j.val := by
      refine sum_le_sum fun j _ => ?_
      split
      · exact le_rfl
      · unfold datePrice; positivity
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (datePrice k n)]
      simp only [datePrice, ← sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (take_le_book _ _)) (by positivity)

#print axioms datedInvoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
