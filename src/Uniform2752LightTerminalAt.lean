import Uniform2754LightLoadPlan
set_option autoImplicit false

/-! UNTESTED (never built; amine-only imports). Allowance-parametric form of
`BudgetBlock.terminal` and `terminal_of_load_plan` (amine: Uniform2754LightBudgetBlock / LightLoadPlan).
The only 2,753-tied numeral in the terminal is the allowance `117578906000` (117.578906 uG, in billionths);
`natural_terminal_of_local` and `BudgetBlock` already carry no allowance.  Here it is an argument `A`;
the 2,752 caller supplies the 2,752 allowance (not on main; no value is assumed here).
Not claimed: that `dutyPrice (naturalDeck gridUnit)` and the per-load `LocalBudget` certificates are the
same at 2,752; they are only reused if the deck and loads are unchanged. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
namespace BankLoad

theorem BudgetBlock.terminal_at (A : ℕ) {a b : ℕ} (three : LocalBudget 2 a)
    (later : BudgetBlock 3 28 b) (room : a + b ≤ A) :
    ∃ cap : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, cap t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, cap t) ≤ A := by
  have start : BudgetBlock 2 3 a := three.block
  obtain ⟨cap, total, loads⟩ := start.join later
  exact ⟨cap, natural_terminal_of_local cap (fun t lo => loads t lo t.isLt), total.trans room⟩

def loadPlanCheckAt (A : ℕ) (cap : ℕ → ℕ) :=
  decide (cap 3 + _root_.Uniform2754.LightCost.sumTo (fun j => cap (3+j+1)) 25 ≤ A)

theorem terminal_of_load_plan_at (A : ℕ) (cap : ℕ → ℕ) (three : LocalBudget 2 (cap 3))
    (later : ∀ t : Fin 28, 3 ≤ t.val → BudgetBlock t.val (t.val+1) (cap (t.val+1)))
    (room : loadPlanCheckAt A cap = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A := by
  unfold loadPlanCheckAt at room
  refine BudgetBlock.terminal_at A three (BudgetBlock.of_cells 3 25 cap ?_) (of_decide_eq_true room)
  intro j hj
  exact later ⟨3+j, by omega⟩ (show 3 ≤ 3+j by omega)

#print axioms BudgetBlock.terminal_at
#print axioms terminal_of_load_plan_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
