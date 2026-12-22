import Uniform2754LightMarkedCharge
import Uniform2754LightThreePaid

/-! UNTESTED. The sum reads only the allocation. All eight stages can be checked independently for each width. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def markedRowCheck (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (T W : Arrivals) (b : ℕ) (i : Fin 3) (a : ℕ) :=
  rowOk (F.markedCharge t hits T W b i) (billWeight t i.val) (stagePair b) a

def markedAllocation (a : ℕ → Fin 3 → ℕ) (cap : ℕ) :=
  decide (((List.range 24).map fun j =>
    a (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤ cap * 10^6)

theorem marked_paid (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T W : Arrivals) (a : ℕ → Fin 3 → ℕ) (cap : ℕ)
    (rows : ∀ b < 8, ∀ i, F.markedRowCheck t hits T W b i (a b i) = true)
    (total : markedAllocation a cap = true) :
    ((List.range 24).map fun j =>
      F.markedUnits t tags slots extra hits T W (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum ≤
        cap * 10^6 := by
  unfold markedAllocation at total
  refine le_trans (list_sum_map_le _ _ _ ?_) (of_decide_eq_true total)
  intro j hj
  have lt := List.mem_range.mp hj
  have hb : j/3 < 8 := by omega
  rw [markedUnits_charge F t tags slots extra hits T W (j/3) hb]
  exact least_of_rowOk _ _ _ _ (rows (j/3) hb ⟨j%3, Nat.mod_lt _ (by decide)⟩)

#print axioms marked_paid
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
