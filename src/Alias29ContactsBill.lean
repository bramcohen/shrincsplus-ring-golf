import Alias29ContactsGrid
import Alias29ContactsGridLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
section
variable (k : Fin 3) {n : ℕ} (hn : 0 < n) (b : Build k n)
theorem integratedRepair :
    avg (fun b : Build k n => (physical k hn b).repair) = avg (fun a : Bucket n => additional k a) := by
  refine Eq.trans ?_ (integrated k (fun a : Bucket n => additional k a))
  apply congrArg avg
  funext y
  exact guardMean (fun c => additional k (present k y c))

def normalizedOwners (u n : ℕ) (F : Next) := ownerNumerator u n F / (u:ℚ)^n

theorem integratedDirect (cap : n ≤ 28)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ z j, 0 ≤ F b z j)
    (price : ∀ b < 11, Step (Fin n) (Event.width k) b (F b) (F (b+1)))
    (last : ∀ z i, i ≤ 65 → endPrice n unitScale z i / unitScale ≤ F 11 z i) :
    avg (fun b : Build k n => (physical k hn b).direct) ≤
      Load.unitCap k * normalizedOwners (Event.width k) n (F 0) := by
  let : Nonempty (Fin n → Event.Other k) := ⟨fun _ => ⟨0,by positivity⟩⟩
  have m (v) : tariff k (Load.unitCap k) v ≤ unitScale := by
    unfold tariff
    split
    · rw [coreSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact commonScale k
    exact scalePos.le
  have h := wholeFront k _ (tariffPos k (Load.capPos k))
    (show Fintype.card (Fin n) ≤ 28 by simpa using cap) scalePos m
    (fun v hv => if_neg (not_lt.mpr hv)) nz price (by rwa [Fintype.card_fin])
  rw [tariffTotal,Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  change avg (fun b : Build k n =>
    totalFront k _ (tariffPos k (Load.capPos k)) b.1 b.2.1) = _
  simp_rw [avgProd,avgConst]

theorem cellDirect (cap : n ≤ 28)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ z j, 0 ≤ F b z j)
    (price : ∀ b < 11, Step (Fin n) (Event.width k) b (F b) (F (b+1)))
    (last : ∀ z i, i ≤ 65 → endPrice n unitScale z i / unitScale ≤ F 11 z i) :
    avg (fun b : Build k n => Load.directFee (physical k hn b)) ≤
      avg (fun a : Bucket n => additional k a) + Load.unitCap k * normalizedOwners (Event.width k) n (F 0) := by
  refine (avgMono (fun b : Build k n => add_le_add (le_refl (physical k hn b).repair) (min_le_left (physical k hn b).direct
    (physical k hn b).first))).trans ?_
  rw [avgPlus,integratedRepair]
  exact add_le_add le_rfl (integratedDirect k hn cap nz price last)
#print axioms cellDirect
end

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
