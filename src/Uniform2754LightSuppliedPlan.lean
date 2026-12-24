import Uniform2754LightLoadPlan
import Uniform2754LightThreeSupplied
import Uniform2754LightLaterSupplied

/-! UNTESTED. Per-load modules can hide their tables behind existential proofs. Only the allowance function is shared. -/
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

structure SuppliedPlan (cap : ℕ → ℕ) : Prop where
  three : ∃ base tags hits a, FittedLoad.ThreeSupplied base tags hits a (cap 3)
  later : ∀ t : Fin 28, 3 ≤ t.val → ∃ cuts base first last tags slots extra hits T W a,
    LaterSupplied t cuts base first last tags slots extra hits T W a (cap (t.val+1))
  room : loadPlanCheck cap = true

theorem SuppliedPlan.terminal {cap : ℕ → ℕ} (ok : SuppliedPlan cap)
    : ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ 117578906000 := by
  obtain ⟨_, _, _, _, start⟩ := ok.three
  have later (t : Fin 28) (lo : 3 ≤ t.val) : BudgetBlock t.val (t.val+1) (cap (t.val+1)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, paid⟩ := ok.later t lo
    exact paid.block lo
  exact terminal_of_load_plan cap start.paid later ok.room

#print axioms SuppliedPlan.terminal
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
