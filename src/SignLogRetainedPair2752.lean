import SignLogRetainedDraw2752

/-! See SignLogRetainedPair2752.md. -/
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
open Stores.UpperOffer (Snapshot regs)
open Stores.UpperOffer.Callback (Completed Back)
open Attached.Route.LowerCall (parent Safe Preserved)
variable {r : Retained x d w z s i} {l : Attached.Layer} {before out v : MachineState}

theorem callbackPairKept {h : Tree} {ans : BitVec 256}
    (dn : Completed h v out ans) (pair : Stores.UpperOffer.Pair (regs v)) :
    callbackPair out = callbackPair v := by
  have eq (q : Word) (entry : Stores.UpperOffer.Entry q) (a : Word) (ha : a.toNat ≤ 8) :
      out.getMem (q+a) = v.getMem (q+a) := by
    obtain ⟨lo,hi,_⟩ := entry
    have calc : (q+a).toNat = q.toNat + a.toNat := by
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    apply dn.frame
    · unfold Stores.UpperOffer.Callback.Away Stores.UpperOffer.Callback.Unchanged
        Stores.UpperOffer.Outside
      exact ⟨.inr (by omega),.inr (by omega),.inr (by omega),by omega⟩
    · omega
  have lo (q : Word) (entry : Stores.UpperOffer.Entry q) : out.getMem q = v.getMem q := by
    simpa only [add_zero] using eq q entry 0 (by decide)
  have left : out.getReg .x17 = v.getReg .x17 := congrArg Snapshot.left dn.snapshot
  have right : out.getReg .x18 = v.getReg .x18 := congrArg Snapshot.right dn.snapshot
  unfold callbackPair
  rw [left,right,lo (v.getReg .x17) pair.1,lo (v.getReg .x18) pair.2,
    eq (v.getReg .x17) pair.1 8 (by decide),eq (v.getReg .x18) pair.2 8 (by decide)]

theorem StageReturn.address (stage : StageReturn x d l before out)
    (r : Retained x d w z s i) (keep : Attached.Route.LowerCall.Preserved before v) :
    CallbackAddress v r.a (upperIndex (parent l)) := by
  have addr (q : Word) (small : Safe q) (fld : Attached.Route.Fields q) :
      v.getMem q = d.getMem q := (keep q small).trans (stage.req.fields q fld)
  have coord := stage.req.coords
  constructor
  · cases l with
    | ht2 =>
      change (v.getMem 4352).toNat = (layout r.a).1.1.2.2.2.val
      rw [addr 4352 (by unfold Safe; decide) (by unfold Attached.Route.Fields; decide),
        coord.row,r.place,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := x.p.2.2.2.isLt; omega)]
    | ht1 =>
      change (v.getMem 4344).toNat = (layout r.a).1.1.2.2.1.val
      rw [addr 4344 (by unfold Safe; decide) (by unfold Attached.Route.Fields; decide),
        coord.slot,r.place,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := x.p.2.2.1.isLt; omega)]
    | ht0 =>
      change (v.getMem 4336).toNat = (layout r.a).1.1.2.1.val
      rw [addr 4336 (by unfold Safe; decide) (by unfold Attached.Route.Fields; decide),
        coord.column,r.place,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := x.p.2.1.isLt; omega)]
  · unfold Verifier.LayerDraw.tree Verifier.DrawEntry.tree Verifier.RingDigits.positions
    rw [addr 4320 (by unfold Safe; decide) (by unfold Attached.Route.Fields; decide),
      coord.packed,r.place]
    try rfl

theorem StageReturn.draw (stage : StageReturn x d l before out) (head : KeptHead r)
    (target : before = targetState r.pr (upperIndex (parent l))) :
    ∃ e, DrawRead r (upperIndex (parent l)) (callbackPair out) e := by
  obtain ⟨v,pair,dn,hit⟩ := stage.call
  have keep : Attached.Route.LowerCall.Preserved before v := fun q hq =>
    ((Attached.Route.LowerCall.kept dn) q hq).symm.trans (stage.keep q hq)
  have word := keep 0x18f0 (by unfold Safe; decide)
  rw [target] at word
  rw [callbackPairKept dn pair]
  exact head.upperDraw (stage.address r keep) word dn hit

def Retained.pair (r : Retained x d w z s i) (l : Fin 4) :=
  callbackPair (match l.val with
    | 0 => s
    | 1 => r.pr.zero.first
    | 2 => r.pr.one.first
    | _ => r.pr.two.first)

theorem KeptHead.draws (head : KeptHead r) (f : Front x d w y u z a b) (k : Held a b s t) :
    ∀ l : Fin 4, ∃ e, DrawRead r l (r.pair l) e := by
  apply HeadTrail.four
  · exact head.ownerDraw f k
  · exact head.stages.zero.draw head rfl
  · exact head.stages.one.draw head rfl
  · exact head.stages.two.draw head rfl

#print axioms Retained.pair

#print axioms callbackPairKept
#print axioms StageReturn.address
#print axioms StageReturn.draw
#print axioms KeptHead.draws
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
