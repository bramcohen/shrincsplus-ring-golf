import Uniform2754ChainBinsValid
import Alias29ContactsFirstAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paths Batch Paired.ChainHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {F : ℕ → Table H}
structure Receipt (u : ℕ) (F : ℕ → Table H) : Prop where
  nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j
  step : ∀ b < 11, Check u b (F b) (F (b+1))
  last : ∀ g i, i ≤ 65 → endCost (tightPrice g) (Fintype.card H) (count g) unitScale i /
    unitScale ≤ F 11 (fun j => kind 11 (g j)) i

def rate (u : ℕ) (F : ℕ → Table H) (i : ℕ) := numerator u (F 0) i / (u:ℚ)^Fintype.card H

variable (k : Fin 3) {n : ℕ}

theorem average (v : Word44) (hw : v.1.val < Event.width k)
    (r : Receipt (Event.width k) F) (i : ℕ) (hi : i ≤ 65) :
    avg (fun a : H → Core k => value (routeOf k) v (unitTerms (routeOf k) v unitScale scalePos.le) a 0 i) ≤
      rate (Event.width k) F i := by
  have hu := widthOK k
  have auth := canonical k
  have q : Good (H:=H) (routeOf k) Prod.fst v (unitTerms (routeOf k) v unitScale scalePos.le) 0 (F 0) :=
    allBlocks hu hw (fun a => by rw [auth.1];exact (a.1).isLt) r.nz
      (fun b hb => validStep hu _ _ _ (r.nz _ hb) (r.step b hb))
      (lastGood _ _ _ hu hw scalePos (tight _ _ _ hu hw r.last)) 0 (by decide)
  have z := root _ _ _ hu auth q i hi
  rw [avg,Fintype.card_fun,coreSize,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,←pow_mul]
  refine (div_le_div_of_nonneg_right z (by positivity)).trans_eq ?_
  rw [mul_comm ((2:ℚ)^_),mul_div_mul_right _ _ (by positivity)]
  rfl

theorem mean (r : Receipt (Event.width k) F) :
    avg (fun a : H → Core k => avg (lineAt k a)) ≤ Load.unitCap k * rate (Event.width k) F 0 := by
  unfold lineAt
  simp_rw [avgSeries]
  conv_rhs => lhs;rw [← tariffTotal k (Load.unitCap k)]
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  unfold front
  simp_rw [linearFactor (routeOf k) v,avgTimes]
  by_cases hu : v.1.val < Event.width k
  · exact mul_le_mul_of_nonneg_left (average k v hu r 0 (by decide)) (tariffPos k (Load.capPos k) v)
  rw [Reentry.tariff,if_neg hu,zero_mul,zero_mul]

theorem direct (r : Receipt (Event.width k) F) :
    avg (fun a : H → Core k => avg (totalFront k _ (tariffPos k (Load.capPos k)) a)) ≤
      Load.unitCap k * rate (Event.width k) F 16 := by
  unfold totalFront
  simp_rw [avgSeries]
  conv_rhs => lhs;rw [← tariffTotal k (Load.unitCap k)]
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  unfold front
  simp_rw [←tie (routeOf k) v _ _ (tariffPos k (Load.capPos k)),valueScale,avgTimes]
  by_cases hu : v.1.val < Event.width k
  · have h : Reentry.tariff k (Load.unitCap k) v ≤ unitScale := by
      rw [Reentry.tariff,if_pos hu,coreSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact commonScale k
    exact mul_le_mul_of_nonneg_left
      ((avgMono fun a => valueUp (routeOf k) v (tariffPos k (Load.capPos k) v) scalePos.le h a 0 16).trans
        (average k v hu r 16 (by decide))) (tariffPos k (Load.capPos k) v)
  have off : Reentry.tariff k (Load.unitCap k) v = 0 := if_neg hu
  rw [mul_eq_zero_of_left off _,mul_eq_zero_of_left off _]


theorem cell (hn : 0 < n) {G : ℕ → Table (Fin n)} (r : Receipt (Event.width k) G) :
    (avg (fun b : Build k n => Load.linearFee (Reentry.physical k hn b)) ≤
      avg (fun a : Bucket n => additional k a) + Load.unitCap k * rate (Event.width k) G 0) ∧
    (avg (fun b : Build k n => Load.directFee (Reentry.physical k hn b)) ≤
      avg (fun a : Bucket n => additional k a) + Load.unitCap k * rate (Event.width k) G 16) := by
  let : Nonempty (Fin n → Event.Other k) := ⟨fun _ => ⟨0,by positivity⟩⟩
  constructor
  · unfold Load.linearFee
    rw [avgPlus,integratedRepair]
    refine add_le_add le_rfl (le_trans (le_of_eq ?_) (mean k r))
    change avg (fun b : Build k n => lineAt k b.1 b.2.1) = _
    simp_rw [avgProd,avgConst]
  refine (avgMono (fun b : Build k n => add_le_add (le_refl (Reentry.physical k hn b).repair)
    (min_le_left (Reentry.physical k hn b).direct (Reentry.physical k hn b).first))).trans ?_
  rw [avgPlus,integratedRepair]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) (direct k r))
  change avg (fun b : Build k n => totalFront k _ (tariffPos k (Load.capPos k)) b.1 b.2.1) = _
  simp_rw [avgProd,avgConst]

abbrev Plan := Fin 3 → (i : Fin 28) → ℕ → Table (Fin (i.val+1))
def ledger (P : Plan) (j : ℕ) : Rates := fun k i =>
  Load.unitCap k * rate (Event.width k) (P k i) j

theorem totals (P : Plan) (r : ∀ k i, Receipt (Event.width k) (P k i)) :
    actualGrid.sumFee Load.linearFee ≤ tableCost repairRate + tableCost (ledger P 0) ∧
    actualGrid.sumFee Load.directFee ≤ tableCost repairRate + tableCost (ledger P 16) := by
  constructor
  · rw [tableSplit,←tablePlus]
    exact tableMono fun k i => (cell k (Nat.succ_pos i.val) (r k i)).1
  rw [tableSplit,←tablePlus]
  exact tableMono fun k i => (cell k (Nat.succ_pos i.val) (r k i)).2

#print axioms totals
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
