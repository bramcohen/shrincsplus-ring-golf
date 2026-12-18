import Uniform2753Residual
import Uniform2753ProjectedJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
open Finset Contacts Batch Ordered.Census
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

/-- The projection premise reduces to upper bounds for jointBill on each profile grid. -/
theorem adjustmentMono
    (M : Fin 3 → Fin 28 → Fin 44 → Reentry.Uniform2754.HighSource.LateCount.Full.Profile → ℚ)
    (up : ∀ c ∈ upperCells, ∀ p ∈ needDates c.2,
      ∀ q ∈ Reentry.Uniform2754.HighSource.LateCount.Full.grid (c.2.val+1),
      Reentry.Uniform2754.HighSource.LateCount.Full.jointBill c.1 (c.2.val+1) p.val q ≤
        M c.1 c.2 p q) :
    (∑ c ∈ upperCells, adjustment c.1 c.2) ≤
      ∑ c ∈ upperCells, ∑ p ∈ needDates c.2, Late.profileBill p c.1 c.2 (M c.1 c.2 p) := by
  refine sum_le_sum fun c hc => ?_
  unfold adjustment
  exact sum_le_sum fun p hp => Late.profileMono p c.1 c.2 (up c hc p hp)

/-- The same with the concrete grouped label price. No majorant or rate hypothesis remains. -/
theorem adjustmentGrouped :
    (∑ c ∈ upperCells, adjustment c.1 c.2) ≤
      ∑ c ∈ upperCells, ∑ p ∈ needDates c.2,
        Late.profileBill p c.1 c.2 (Late.countPriceByLabel p c.1 c.2) :=
  adjustmentMono (fun k i p => Late.countPriceByLabel p k i) fun c _ p _ q _ => Late.jointByLabel p c.1 c.2 q

/-- Finite arithmetic interface: per-row rational ceilings for any valid masses. -/
theorem projOfRows
    (M : Fin 3 → Fin 28 → Fin 44 → Reentry.Uniform2754.HighSource.LateCount.Full.Profile → ℚ)
    (up : ∀ c ∈ upperCells, ∀ p ∈ needDates c.2,
      ∀ q ∈ Reentry.Uniform2754.HighSource.LateCount.Full.grid (c.2.val+1),
      Reentry.Uniform2754.HighSource.LateCount.Full.jointBill c.1 (c.2.val+1) p.val q ≤
        M c.1 c.2 p q)
    (R : Fin 3 → Fin 28 → ℚ) (P : ℚ)
    (rows : ∀ c ∈ upperCells,
      (∑ p ∈ needDates c.2, Late.profileBill p c.1 c.2 (M c.1 c.2 p)) ≤ R c.1 c.2)
    (total : (∑ c ∈ upperCells, R c.1 c.2) ≤ P) :
    (∑ c ∈ upperCells, adjustment c.1 c.2) ≤ P :=
  (adjustmentMono M up).trans ((sum_le_sum rows).trans total)

#print axioms adjustmentGrouped
#print axioms projOfRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
