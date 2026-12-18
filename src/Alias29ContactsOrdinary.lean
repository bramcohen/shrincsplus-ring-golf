import Alias29ContactsTarget
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H] (k : Fin 3) (a : H → Ticket)

def ordinaryMass := avg (fun r : Ticket => Masks.ind (ordinaryEvent k a r))

theorem ordinaryCharge (hq : 0 < Fintype.card H) (cap : Fintype.card H ≤ 28)
    (e : (H → Ticket) → ℚ) (he : ∀ j, 0 ≤ e j)
    {c s : ℚ} (hc : 0 < c) (hs : 0 ≤ s) (small : s / ((Event.width k:ℚ)*2^44) ≤ c)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ z j, 0 ≤ F b z j)
    (price : ∀ b < 11, Step H (Event.width k) b (F b) (F (b+1)))
    (last : ∀ z i, i ≤ 65 → endPrice (Fintype.card H) c z i / c ≤ F 11 z i) :
    avg (fun a => Moment.fee Moment.width (e a + s * ordinaryMass k a)) ≤
    avg e + s * (ownerNumerator (Event.width k) (Fintype.card H) (F 0) /
      (Event.width k:ℚ)^Fintype.card H) := by
  have m (v) : tariff k s v ≤ c := by
    unfold tariff
    split
    · rw [coreSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact small
    exact hc.le
  have t := ticketCharge k (tariff k s) (tariffPos k hs) hq cap e he hc m
    (fun v hv => if_neg (not_lt.mpr hv)) nz price last
  simp_rw [throughTarget k _ hs,tariffTotal] at t
  exact t
#print axioms ordinaryCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry
