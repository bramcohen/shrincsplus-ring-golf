import Alias29ContactsGrid
import Alias29ContactsGridDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
abbrev Rates := Fin 3 → Fin 28 → ℚ
def tableCost (r : Rates) := ∑ k, ∑ i, Load.commonPrice k i * r k i
def repairRate : Rates := fun k i => avg (fun a : Bucket (i.val+1) => additional k a)
def ordinaryRate : Rates := fun k i => avg (fun a : Bucket (i.val+1) =>
  Load.unitCap k * ordinaryMass k a)
def tableRead (f : Block → ℚ) : Rates := fun k i =>
  avg (fun b : Build k (i.val+1) => f (physical k (Nat.succ_pos i.val) b))
theorem tableSplit (f : Block → ℚ) :
    actualGrid.sumFee f = tableCost (tableRead f) := by
  unfold Load.Grid.sumFee tableCost
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [show tableRead f k i = _ from (cellMean k i f).symm,Law.ev,mul_sum]
  apply sum_congr rfl
  intro b _
  exact mul_assoc _ _ _
theorem tableMono {x y : Rates} (h : ∀ k i, x k i ≤ y k i) : tableCost x ≤ tableCost y := by
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left (h k i)
  unfold Load.commonPrice Load.common
  positivity
theorem tablePlus (x y : Rates) :
    tableCost (fun k i => x k i + y k i) = tableCost x + tableCost y := by
  simp only [tableCost,mul_add,sum_add_distrib]

abbrev Plan := Fin 3 → Fin 28 → ℕ → Next
structure Certified (P : Plan) : Prop where
  nz : ∀ k i b, b ≤ 11 → ∀ z j, 0 ≤ P k i b z j
  step : ∀ k i b, b < 11 → Step (Fin (i.val+1)) (Event.width k) b (P k i b) (P k i (b+1))
  last : ∀ k i z j, j ≤ 65 → endPrice (i.val+1) unitScale z j / unitScale ≤ P k i 11 z j

def quoteOwners (P : Plan) : Rates := fun k i =>
  Load.unitCap k * normalizedOwners (Event.width k) (i.val+1) (P k i 0)
theorem tableDirect {P : Plan} (h : Certified P) :
    actualGrid.sumFee Load.directFee ≤ tableCost repairRate + tableCost (quoteOwners P) := by
  rw [tableSplit,←tablePlus]
  exact tableMono fun k i =>
    cellDirect k (Nat.succ_pos i.val) i.isLt (h.nz k i) (h.step k i) (h.last k i)
theorem tableLinear :
    actualGrid.sumFee Load.linearFee = tableCost repairRate + tableCost ordinaryRate := by
  rw [tableSplit,←tablePlus]
  apply congrArg tableCost
  funext k i
  unfold tableRead
  rw [integratedLinear]
  rw [repairRate,ordinaryRate,←avgPlus]
  exact congrArg avg (funext (fun a => allRegular k a))
#print axioms tableDirect
#print axioms tableLinear
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
