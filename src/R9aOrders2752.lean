import R9aRepair2752
import SignLogInstalledOwner2752

/-! See R9aOwner2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.SignRows (Stages AddressStages)
open Scan.TargetStages (S visit model launch ownerStart Covers C R)
variable {sk : SecretKey} {m : Message} {h : Hash} {p : Place}
  {sa : Salt} {a : BitVec 256} {retained : Place → Bool} {mark : Mark}

open Alias29.SearchCost (lost)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Uniform2752.GiveUp.LogRows.Orders (Index)
open Uniform2752.CountScreen (newCT)
open InstalledRows (ReadyOrder response mask prepared_loss)

def WinningOrder (sk : SecretKey) (m : Message) (h : Hash) (p : Place)
    (sa : Salt) (a : BitVec 256) : Prop :=
  ∃ (c : Fin (newCT 0)) (xs : List Index),
    ReadyOrder (mask p h) c (response p (mask p h)) xs
      (ownerStart (evalWithAnswerFn h (launch sk m)) sa a p ((S sk m sa a).r1 h p).2.2) ∧
    lost (strictHit c) (matchOffer c) (response p (mask p h)) xs 14 = false

theorem WinningOrder.present (w : WinningOrder sk m h p sa a) :
    ((S sk m sa a).r0 h p).2 = some () := by
  obtain ⟨c,xs,ready,win⟩ := w
  cases e : ((S sk m sa a).r0 h p).2 with
  | some u => cases u; rfl
  | none =>
    have bad : Uniform2752.GiveUp.LogRows.localFailure 0 p (S sk m sa a) h h := e
    have miss := prepared_loss (ref := h) (g := h) (sk := sk) (m := m) (p := p)
      (sa := sa) (a := a) ready bad
    exact (Bool.false_ne_true (win.symm.trans miss)).elim

theorem owner_of_orders
    (recall : ∀ v, retained v = true → ∀ r b, Passed (S sk m r b) h v →
      WinningOrder sk m h v r b) : Owner (S sk m) h retained := by
  intro v live t b u y _ pass _
  rw [(recall v live u y pass).present]
  rfl

theorem WinningOrder.successful (w : WinningOrder sk m h p sa a)
    (up : Passed (S sk m 0 0) h p) :
    evalWithAnswerFn h (visit sk m sa a p) = Sum.inr () := by
  have pass : Passed (S sk m sa a) h p := up
  rw [Scan.TargetStages.compose,Stages.compose_eval,Stages.outcome,
    if_pos pass.1,if_pos pass.2.1,if_pos pass.2.2,w.present]

structure PickedOrders (sk : SecretKey) (m : Message) (mark : Mark)
    (h : Hash) (retained : Place → Bool) : Prop where
  upper : ∀ v, retained v = true → Passed (S sk m 0 0) h v
  orders : ∀ v, retained v = true → ∀ r b, pick mark b = some v → WinningOrder sk m h v r b

theorem positive_of_picked (rows : PickedOrders sk m mark h retained) :
    ∀ v, retained v = true → ∃ t b o, evalWithAnswerFn h (visit sk m t b v) = Sum.inr o := by
  intro v live
  obtain ⟨b,hit⟩ := picked_at mark v
  exact ⟨0,b,(),(rows.orders v live 0 b hit).successful (rows.upper v live)⟩

theorem PickedOrders.owner (rows : PickedOrders sk m mark h retained) :
    Owner (paidModel sk m mark).S h retained := by
  intro v live t b u y _ _ _
  change ((S sk m u (repair mark y v)).r0 h v).2.isSome = true
  rw [(rows.orders v live u _ (repair_picks mark y v)).present]
  rfl

theorem PickedOrders.positive (rows : PickedOrders sk m mark h retained) :
    ∀ v, retained v = true → ∃ t b o,
      evalWithAnswerFn h ((paidModel sk m mark).visit t b v) = Sum.inr o := by
  intro v live
  obtain ⟨b,hit⟩ := picked_at mark v
  refine ⟨0,b,(),?_⟩
  rw [paid_visit sk m 0 hit]
  exact (rows.orders v live 0 b hit).successful (rows.upper v live)

#print axioms WinningOrder

#print axioms WinningOrder.present
#print axioms owner_of_orders
#print axioms WinningOrder.successful
#print axioms positive_of_picked
#print axioms PickedOrders.owner
#print axioms PickedOrders.positive
end Alias29.U2752.SignerLog.Reader.Replay
end
