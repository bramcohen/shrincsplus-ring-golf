import Uniform2754LightLocalBudget

/-! UNTESTED. Blocks use half-open intervals of load indices. A merge
uses only two subtotal bounds and the common endpoint. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

def BudgetBlock (lo hi paid : ℕ) : Prop :=
  ∃ cap : Fin 28 → ℕ, (∑ t, cap t) ≤ paid ∧
    ∀ t : Fin 28, lo ≤ t.val → t.val < hi → LocalBudget t (cap t)

theorem LocalBudget.mono {t : Fin 28} {a b : ℕ} (h : LocalBudget t a) (le : a ≤ b) :
    LocalBudget t b := by
  unfold LocalBudget at h ⊢
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity))

theorem LocalBudget.block {t : Fin 28} {a : ℕ} (h : LocalBudget t a) :
    BudgetBlock t.val (t.val+1) a := by
  refine ⟨fun j => if j = t then a else 0, by simp, ?_⟩
  intro j lo hi
  have e : j = t := Fin.ext (by omega)
  subst j
  simpa only [if_pos rfl] using h

theorem BudgetBlock.join {lo mid hi a b : ℕ}
    (left : BudgetBlock lo mid a) (right : BudgetBlock mid hi b) :
    BudgetBlock lo hi (a+b) := by
  obtain ⟨p, hp, L⟩ := left
  obtain ⟨r, hr, R⟩ := right
  refine ⟨fun t => p t + r t, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    exact Nat.add_le_add hp hr
  · intro t hlo hhi
    by_cases h : t.val < mid
    · exact (L t hlo h).mono (Nat.le_add_right _ _)
    · exact (R t (by omega) hhi).mono (Nat.le_add_left _ _)

#print axioms LocalBudget.block
#print axioms BudgetBlock.join
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
