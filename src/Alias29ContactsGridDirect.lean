import Alias29ContactsGridLinear
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 6500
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
end Short2755.Primary.RootGame.Alias29.Reentry
