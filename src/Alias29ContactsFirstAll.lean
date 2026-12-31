import Alias29ContactsFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
variable {H : Type} [Fintype H] [DecidableEq H] (k : Fin 3)

def lineAt (a : H → Core k) (y : Strip H) :=
  let t := front k _ (tariffPos k (Load.capPos k)) a y
  ∑ v, t.x v * t.m v

theorem firstAggregate (hq : Fintype.card H ≤ 28)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H (Event.width k) b (F b) (F (b+1)))
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) unitScale s i / unitScale ≤ F 11 s i) :
    avg (fun a : H → Core k => avg (lineAt k a)) ≤
    Load.unitCap k * (firstNumerator (Event.width k) (Fintype.card H) (F 0) /
      (Event.width k:ℚ)^Fintype.card H) := by
  unfold lineAt
  simp_rw [avgSeries]
  conv_rhs => lhs;rw [← tariffTotal k (Load.unitCap k)]
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  unfold front
  simp_rw [linearFactor (routeOf k) v,avgTimes]
  by_cases hu : v.1.val < Event.width k
  · exact mul_le_mul_of_nonneg_left (firstPrice (routeOf k) Prod.fst v (widthOK k) hu
      (canonical k) (coreSize k) hq nz price last) (tariffPos k (Load.capPos k) v)
  rw [tariff,if_neg hu,zero_mul,zero_mul]

def quoteFirst (P : Plan) : Rates := fun k i =>
  Load.unitCap k * (firstNumerator (Event.width k) (i.val+1) (P k i 0) /
      (Event.width k:ℚ)^(i.val+1))
theorem firstCellRate {P : Plan} (h : Certified P) (i : Fin 28) :
    tableRead Load.linearFee k i ≤ repairRate k i + quoteFirst P k i := by
  let n := i.val+1
  let : Nonempty (Fin n → Event.Other k) := ⟨fun _ => ⟨0,by positivity⟩⟩
  have a := firstAggregate k (show Fintype.card (Fin n) ≤ 28 by rw [Fintype.card_fin];exact i.isLt)
    (h.nz k i) (h.step k i) (by rw [Fintype.card_fin];exact h.last k i)
  rw [Fintype.card_fin] at a
  unfold tableRead Load.linearFee
  rw [avgPlus,integratedRepair]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) a)
  change avg (fun b : Build k n => lineAt k b.1 b.2.1) = _
  simp_rw [avgProd,avgConst]
theorem tableFirst {P : Plan} (h : Certified P) :
    actualGrid.sumFee Load.linearFee ≤ tableCost repairRate + tableCost (quoteFirst P) := by
  rw [tableSplit,←tablePlus]
  exact tableMono (fun k => firstCellRate k h)
#print axioms tableFirst
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
