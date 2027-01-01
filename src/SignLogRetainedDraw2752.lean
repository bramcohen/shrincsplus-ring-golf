import SignLogRetainedPacket2752

/-! See SignLogRetainedDraw2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile observed)
open PathWire.Selected (Offer Opp Tail)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (Done)
open Uniform2752.Digest (Accepted pick layout good)
open Uniform2752.GiveUp.Phys.LogCapPrefix
open Verifier.Descriptors (profileIndex)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
attribute [local irreducible] msg Alias29.Contest.SaltWire.index
open Attached.Route (HeadFrame HeadTrail OwnerInputs)
open PathWire (Span)
open Alias29.Images.FieldTree (Node InMerkle)
open Verifier.Reference.Selected (leafWord)
variable {x : Paid} {d w u z a b s t i : MachineState} {y : ℕ}
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.Images.FieldTree.Sr (wireHWots TAG_H_WOTS)
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
open Attached.Route.HeadTrail (targetState labels)
open Stores.UpperOffer (Tree)
open Stores.UpperOffer.Callback (Completed Back drawn_iff)
variable {r : Retained x d w z s i}

theorem KeptHead.residue (kept : KeptHead r) (l : Fin 4) :
    ((targetState r.pr l).getMem 0x18f0).toNat = labels r.pr l % newCT l.val := by
  have ct : ∀ j : Fin 4, 0 < newCT j.val ∧ newCT j.val < 2^64 := by decide +kernel
  rw [kept.target,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (lt_trans (Nat.mod_lt _ (ct l).1) (ct l).2)]

theorem Front.drawAddress (f : Front x d w y u z a b) (k : Held a b s t)
    (r : Retained x d w z s i) : CallbackAddress s r.a 0 := by
  constructor
  · change (s.getMem 4328).toNat = (layout r.a).1.1.1.val
    rw [k.left 4328 (by decide),f.pair.first.ready.fields 4328 (by decide) (by decide),
      f.ring.fields 4328 (by unfold Attached.Route.Fields; decide),f.ring.coords.first,
      r.place,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := x.p.1.isLt; omega)]
  · unfold Verifier.LayerDraw.tree Verifier.DrawEntry.tree Verifier.RingDigits.positions
    rw [k.left 4320 (by decide),f.pair.first.ready.fields 4320 (by decide) (by decide),
      f.ring.fields 4320 (by unfold Attached.Route.Fields; decide),f.ring.coords.packed,r.place]
    try rfl

theorem KeptHead.ownerTarget (kept : KeptHead r) (f : Front x d w y u z a b)
    (k : Held a b s t) : (s.getMem 0x18f0).toNat = labels r.pr 0 % newCT 0 := by
  have target := kept.residue 0
  change (r.pr.ring.getMem 0x18f0).toNat = labels r.pr 0 % newCT 0 at target
  rw [r.ring] at target
  rw [k.left 0x18f0 (by decide),
    f.pair.first.ready.saved 0x18f0 (by decide) (by decide) (by decide)]
  exact target

structure DrawRead (r : Retained x d w z s i) (l : Fin 4) (p : Pair)
    (v : Draw.Entry l.val) : Prop where
  decoded : Draw.decode l.val (Verifier.FirstPlain.bits x.h r.a l p) = some v
  covered : (layer l.val).Covers v.word
  carry : v.carry = labels r.pr l % newCT l.val

theorem KeptHead.ownerDraw (kept : KeptHead r) (f : Front x d w y u z a b)
    (k : Held a b s t) : ∃ v, DrawRead r 0 (callbackPair s) v := by
  obtain ⟨v,parse,carry,_,_,screen⟩ := (r.offer.done.selected_draw.mp r.offer.hit).1
  rw [(f.drawAddress k r).owner] at parse
  exact ⟨v,parse,screen.2.1,carry.trans (kept.ownerTarget f k)⟩

theorem KeptHead.upperDraw (kept : KeptHead r) {h : Tree} {v out : MachineState}
    (ad : CallbackAddress v r.a (upperIndex h))
    (target : v.getMem 0x18f0 = (targetState r.pr (upperIndex h)).getMem 0x18f0)
    (dn : Completed h v out (x.h (Stores.UpperOffer.query h v))) (hit : Back h out 1) :
    ∃ e, DrawRead r (upperIndex h) (callbackPair v) e := by
  obtain ⟨draw,screen,_⟩ := dn.selected_iff.mp hit
  obtain ⟨e,parse,carry,_,word⟩ := (drawn_iff _ _ _).mp draw
  have covered : (layer h.idx).Covers e.word := by
    rw [word]
    exact screen.2.1
  rw [ad.upper] at parse
  rw [target] at carry
  exact ⟨e,parse,covered,carry.trans (kept.residue (upperIndex h))⟩

#print axioms KeptHead.residue
#print axioms Front.drawAddress
#print axioms KeptHead.ownerTarget
#print axioms KeptHead.ownerDraw
#print axioms KeptHead.upperDraw
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
