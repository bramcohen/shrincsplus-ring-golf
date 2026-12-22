import Uniform2754LightRowPlan
import Uniform2754LightLoadPlan
import Uniform2754LightThreeAllocation
import Uniform2754LightMarkedAllocation

/-! UNTESTED. The minimal caps are a constructive witness. If their sum is too large, increasing any individual cap cannot help. -/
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

open _root_.Uniform2754.LightRowPlan

theorem allocation_three_min (a : _root_.Uniform2754.LightRowPlan.Rows) (c : ℕ) :
    FittedLoad.allocationCheck a c = true ↔ _root_.Uniform2754.LightRowPlan.cap 3 a ≤ c := by
  rw [cap_le, FittedLoad.allocationCheck, decide_eq_true_eq]
  rfl

theorem allocation_later_min (q : ℕ) (lo : 4 ≤ q) (a : _root_.Uniform2754.LightRowPlan.Rows) (c : ℕ) :
    FittedLoad.markedAllocation a c = true ↔ _root_.Uniform2754.LightRowPlan.cap q a ≤ c := by
  rw [cap_le, FittedLoad.markedAllocation, decide_eq_true_eq]
  simp only [_root_.Uniform2754.LightRowPlan.total, if_neg (show q ≠ 3 by omega)]

theorem rowPlan_iff (a : ℕ → _root_.Uniform2754.LightRowPlan.Rows) :
    _root_.Uniform2754.LightRowPlan.check a = true ↔
      ∃ c : ℕ → ℕ, loadPlanCheck c = true ∧
        FittedLoad.allocationCheck (a 3) (c 3) = true ∧
        ∀ q, 4 ≤ q → q ≤ 28 → FittedLoad.markedAllocation (a q) (c q) = true := by
  constructor
  · intro ok
    exact ⟨fun q => _root_.Uniform2754.LightRowPlan.cap q (a q), ok, (allocation_three_min _ _).mpr le_rfl,
      fun q lo _ => (allocation_later_min q lo _ _).mpr le_rfl⟩
  · rintro ⟨c, room, first, later⟩
    simp only [loadPlanCheck, _root_.Uniform2754.LightRowPlan.check, decide_eq_true_eq,
      lightSumTo_eq] at room ⊢
    refine le_trans (Nat.add_le_add ((allocation_three_min _ _).mp first) ?_) room
    refine sum_le_sum fun j hj => ?_
    have h := mem_range.mp hj
    exact (allocation_later_min (3+j+1) (by omega) _ _).mp (later _ (by omega) (by omega))

#print axioms rowPlan_iff
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
