import Uniform2754LightBudgetBlock
import Uniform2754LightCost

/-! UNTESTED. The allowance at q pays index q-1. No dummy entries below load three are charged. -/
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

open _root_.Uniform2754.LightCost

theorem BudgetBlock.of_cells (lo n : ℕ) (cap : ℕ → ℕ)
    (cells : ∀ j < n, BudgetBlock (lo+j) (lo+j+1) (cap (lo+j+1))) :
    BudgetBlock lo (lo+n) (_root_.Uniform2754.LightCost.sumTo (fun j => cap (lo+j+1)) n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, by simp [_root_.Uniform2754.LightCost.sumTo], ?_⟩
    intro t low high
    omega
  | succ n ih =>
    rw [_root_.Uniform2754.LightCost.sumTo, Nat.add_succ]
    exact (ih (fun j hj => cells j (by omega))).join (cells n (by omega))

def loadPlanCheck (cap : ℕ → ℕ) :=
  decide (cap 3 + _root_.Uniform2754.LightCost.sumTo (fun j => cap (3+j+1)) 25 ≤ 117578906000)

theorem terminal_of_load_plan (cap : ℕ → ℕ) (three : LocalBudget 2 (cap 3))
    (later : ∀ t : Fin 28, 3 ≤ t.val → BudgetBlock t.val (t.val+1) (cap (t.val+1)))
    (room : loadPlanCheck cap = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ 117578906000 := by
  unfold loadPlanCheck at room
  refine BudgetBlock.terminal three (BudgetBlock.of_cells 3 25 cap ?_) (of_decide_eq_true room)
  intro j hj
  exact later ⟨3+j, by omega⟩ (show 3 ≤ 3+j by omega)

#print axioms terminal_of_load_plan
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
