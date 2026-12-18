import Uniform2754ChainWarmProofTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

/-- Every width and first-position pair provides an initial table, seven
    propagation inequalities and an upper bound at the terminal. -/
structure Receipts (unit : ℕ) (i : Fin 28) (K : Local) (cost : Fin 3 → Fin 4 → ℚ) where
  rows : Fin 3 → Fin 4 → ℕ → SumAt Row
  start : ∀ a d, Below (i.val+1) (seed (Event.width a) (i.val+1) (K a d)) (rows a d 7)
  steps : ∀ a d p, p < 7 → Below (i.val+1)
    (push (Event.width a) 26 (i.val+1) (lanes shelf unit (Event.width a))
      (K a d) p (rows a d (p+1))) (rows a d p)
  finish : ∀ a d, rows a d 0
    (eval (Event.width a) 26 (i.val+1) d (lanes shelf unit (Event.width a))
      (finalLane HistU16B8N1.catalogue unit) sharedRaw.expand (K a d) 0) ≤ cost a d

def totalPrice (i : Fin 28) (cost : Fin 3 → Fin 4 → ℚ) :=
  (∑ a,Load.commonPrice a i * ∑ d,Load.unitCap a * cost a d) * 10^6

theorem Receipts.bound {unit : ℕ} {i : Fin 28} {K : Local} {cost : Fin 3 → Fin 4 → ℚ}
    (r : Receipts unit i K cost) (hu : 0 < unit) (hi : 3 ≤ i.val+1) :
    localCharge unit i K ≤ totalPrice i cost := by
  rw [invoiceExact _ _ hi]
  unfold invoice totalPrice
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Load.capPos a)
  exact (traceBound d sharedRaw.expand (K a d)
    (ledger allRanks HistU16B8N1.checked hu (Event.width a) (i.val+1) (by omega))
    (r.rows a d) (r.start a d) (r.steps a d)).trans (r.finish a d)

theorem Receipts.witness {unit : ℕ} {i : Fin 28} {K : Local} {cost : Fin 3 → Fin 4 → ℚ}
    (r : Receipts unit i K cost) (hu : 0 < unit) (hi : 3 ≤ i.val+1)
    {z : ℚ} (check : totalPrice i cost ≤ z) : Witness unit i z :=
  ⟨K,(r.bound hu hi).trans check⟩

#print axioms Receipts.witness
