import Uniform2754OrderedStartOpenPrice
import Uniform2754OrderedStartAdmitShift
import Uniform2754OrderedStartRenewJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}



open Wide.Repair.Hybrid Coins.Account.CarrierTapePaid

def initialAccounts (B s : ℕ) (flags : Fin n → Bool) :=
  fun i => siteAccount B s (2^46) (flags i)

theorem sumTapeAvg {X : Type} [Fintype X] (D : Finset Tape) (f : Tape → X → ℚ) :
    (∑ t ∈ D, avg (f t)) = avg (fun x => ∑ t ∈ D, f t x) := by
  unfold avg
  rw [←sum_div,sum_comm]

theorem jointAdmission {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    {D : Finset Tape} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete f p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ D, represented k (j+1) s y P (goalSeed (j+1) r))
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (flags : Fin n → Bool) (u : Archive n) (T K : Finset (Fin n)) (v : DrawRanks n)
    (g : ℕ) (bs : List ℕ) (E : ℕ → ℕ → ℚ) (dates : Account.calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0 ≤ E K.card (T.card-K.card)) (hs : s ≤ 36)
    (hot : ∀ i, flags i = true → i ∈ occupied (u.initial g bs T K))
    (ok : ∀ t ∈ D, ∃ x, u.admits (j+1) t s g (initialAccounts (j+1) s flags) bs T K x)
    (ne : D.Nonempty) :
    let R := occupied (u.initial g bs T K)
    let c := initialAccounts (j+1) s flags
    (∑ t ∈ D, avg (fun A => renewCount (j+1)
      (u.slice (j+1) t s g (selected (j+1) s S R flags t) c bs) T K (switchRanks T v A) t)) ≤
      jointRate k s j P H w xs R *
        ((Fintype.card Tape : ℚ) * u.price S c s g bs T K E) := by
  let R := occupied (u.initial g bs T K)
  let c := initialAccounts (j+1) s flags
  let V := selected (j+1) s (Density.expand S R) R flags
  obtain ⟨t,ht⟩ := ne
  obtain ⟨x,a⟩ := ok t ht
  have good : ∀ i, Account.sound (c i) := fun i =>
    validSound (readySelected (B:=j+1) hs S R flags hot t i _ (Subset.refl _)) hs
  obtain ⟨sub,idle⟩ := occupiedOrders (u:=u) (bs:=bs) (T:=T) (K:=K) c a.2.2
  have cmp (v' : DrawRanks n) := renewJoint w e hj lo hi target past reprU reprS R
    flags (u.orders g c bs) T K v' hs (c:=c) (fun i => (a.1 i).1) sub idle
  dsimp only
  trans jointRate k s j P H w xs R * ∑ t ∈ tailsOf s D, avg (fun A =>
    renewCount (j+1) (u.slice (j+1) t s g (V t) c bs) T K (switchRanks T v A) t)
  · rw [sumTapeAvg,sumTapeAvg,←Return.avgMultiple]
    exact avgMono fun A => cmp (switchRanks T v A)
  apply mul_le_mul_of_nonneg_left _ (jointRateNN ..)
  trans ∑ _t ∈ tailsOf s D, u.price S c s g bs T K E
  · apply sum_le_sum
    intro t ht
    obtain ⟨x',yes⟩ := admitTails hs ok t ht
    exact (admitted (v:=v) (by omega) dates tbl pos
      (readySelected hs S R flags hot t) yes).trans_eq (priceSelected S flags t)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (priceNN S good pos)

#print axioms Seeds.jointAdmission
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
