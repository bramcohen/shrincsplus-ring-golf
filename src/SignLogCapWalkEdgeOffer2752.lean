import SignLogCapWalkEdgeRoot2752
import SignLogCapWalkPay2752
import SignLogCapWalkDescent2752
import SignLogCapWalkCallback2752

/-! The offer cut of the owner walk (CERT.8.2.4.6 of docs/reduction/Carbon3OwnerWalkLive.md).
With no count left the walk leaves through the empty debit. Otherwise it
pays one offer. The pair registers at `atOffer` are slots at the offer
depth, so `Slots.stored` and `Stored.selected` give the typed return of a
selected reply. A refused reply resumes at the root seek: the live
predicate crosses the callback by `SignLogCapWalkCallback2752`, and the
offer credit pays the pending reserve.

Hypotheses: none beyond the live predicate of the cut being left. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining)
open Signer.Scan.Stores.OwnerOffer (Pair count regs query Children)
open Signer.Scan.Stores.OwnerOffer.Callback (Veto)
open Signer.Scan.Attached.Route (height)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Returned)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {z tree t₀ u : MachineState} {q : Hash} {mark : Mark} {fs : History Place}
  {i j : Nat} {p : Place} {a : Account} {step : Nat} {xs : List Word} {e : Word}

/-- At an offer with no count left, the walk leaves through the empty debit. -/
theorem edge_offer_empty {b : Budget}
    (ret : Retained z tree q mark fs i j p t₀ u)
    (offer : OfferRegs t₀ u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b)
    (empty : count u = 0) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  obtain ⟨_, pc, _⟩ := cut
  have four : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  refine empty_edge ret.retry (ownerTree_link p) offer.stack offer.ctrl ret.link pc empty ?_
  have w := ok.2.2.2
  simp only [phi, reserve] at w
  omega

/-- A selected reply of the callback at an offer is a typed return. -/
theorem offer_selected {v : BitVec 256} {t : MachineState}
    (phys : Physical (height p) q t₀ a u) (ret : Retained z tree q mark fs i j p t₀ u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e))
    (done : Signer.Scan.Stores.OwnerOffer.Callback.Done (ownerTree p) u t v)
    (back : Signer.Scan.Stores.OwnerOffer.Callback.Back (ownerTree p) t 1) : SelectedReturn t := by
  obtain ⟨_, _, _, _, _, left, right⟩ := cut
  obtain ⟨n, row⟩ := ret.row
  exact Stored.selected (Slots.stored (k := Signer.Scan.PathWire.profile p) phys.store.slots
      left right) ret.header row ret.path (Slots.menu phys.store.slots phys.cache (phys.frozen 4376 (.inl (by decide)))) done back

/-- The pair at an offer is a pair of entries. -/
theorem offer_pair (phys : Physical (height p) q t₀ a u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e)) :
    Pair (regs u) := by
  obtain ⟨_, _, _, _, _, left, right⟩ := cut
  exact ⟨phys.store.slots.valid _ _ left, phys.store.slots.valid _ _ right⟩

/-- The offer credit is inside the ordinary budget. -/
theorem offer_room {b : Budget} (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b) : credit u ≤ b.ordinary := by
  have w := ok.2.2.2
  simp only [phi, reserve, usage, credit] at w ⊢
  omega

/-- The offer edge (CERT.8.2.4.6). -/
theorem edge_offer {b : Budget}
    (phys : Physical (height p) q t₀ a u) (ret : Retained z tree q mark fs i j p t₀ u)
    (offer : OfferRegs t₀ u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  by_cases empty : count u = 0
  · exact edge_offer_empty ret offer cut ok empty
  have pc := cut.2.1
  refine paid_edge ret.retry (ownerTree_link p) offer.stack offer.ctrl ret.link pc
    (offer_pair phys cut) ret.offers empty ret.padLt ok.2.2.1 (offer_room ok)
    (fun t done _ back _ => offer_selected phys ret cut done back) ?_
  intro t done go retry small cnt pay
  refine ⟨a, .rootPending step xs e, phys.callback done, ret.callback done retry small,
    by rw [if_neg (by simp [Cut.isOffer])]; exact TreeRegs.callback ret offer done go,
    At.callback offer cut done go, ?_⟩
  obtain ⟨o1, o2, o3, o4⟩ := ok
  refine ⟨o1, o2, ?_, ?_⟩
  · simp only [afterOffer, usage] at o3 ⊢
    omega
  · simp only [afterOffer, usage, phi, reserve, Cut.depth, Cut.phase, credit] at o4 pay ⊢
    omega

#print axioms edge_offer
#print axioms edge_offer_empty
#print axioms offer_selected
#print axioms offer_pair
#print axioms offer_room
end Alias29.U2752.LogCap.OwnerWalk
