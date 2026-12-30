import SignLogRetainedFields2752

/-! See SignLogRetainedDigits2752.md. -/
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
open Verifier.PathBudget (width start repeats handoff leafIndex treeKind shallow)
open Verifier.Reference.Selected (Rows Table rowPair payloadAt Columns tipPacket Edges Joined)
open Keygen.RootPackets (Pair)
open Attached.Route.HeadTrail (targetState labels)
open Uniform2752.CountScreen hiding row
open Stores.UpperOffer (Tree)
open Stores.UpperOffer.Callback (Completed Back)
variable {r : Retained x d w z s i}
open Attached (Layer lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber stepDirection walkHeader maxDepth_eq)
variable {before out : MachineState} {l : Layer} {m : ℕ}
open LowerLeaf (chains rounds)
open Verifier.Reference.Selected (PlainRun Filled)
variable {ys : PairWrite.Ends} {j k : ℕ} {Y : Fin 4 → PairWrite.Ends}
open Attached.Route.LowerCall (parent Safe Preserved)
open Stores.UpperOffer.Callback (drawn_iff)
open Verifier (LayerFields Plain PairsEnd Absorb)
open LowerLeaf (markAddr slot)
variable {v : Draw.Entry (wireIndex l).val}

theorem ownerDigits (f : Front x d w y u z a b) (k : Held a b s t)
    {v : Draw.Entry 0} (got : DrawRead r 0 (r.pair 0) v) :
    v.word = Stores.OwnerOffer.Callback.decoded (x.h (query s)) := by
  obtain ⟨e,parse,_,_,word,_⟩ := (r.offer.done.selected_draw.mp r.offer.hit).1
  rw [(f.drawAddress k r).owner] at parse word
  rw [(f.drawAddress k r).owner]
  have eq : v = e := Option.some.inj (got.decoded.symm.trans parse)
  rw [eq,word]

theorem StageReturn.upperDigits (stage : StageReturn x d l before out)
    {e : Draw.Entry (upperIndex (parent l)).val}
    (got : DrawRead r (upperIndex (parent l)) (callbackPair out) e)
    (j : Fin ((layer (upperIndex (parent l)).val).plain + 9)) :
    (Reveal.digit out j.val).toNat = e.word j := by
  obtain ⟨v,pair,dn,hit⟩ := stage.call
  have keep : Preserved before v := fun q hq =>
    ((Attached.Route.LowerCall.kept dn) q hq).symm.trans (stage.keep q hq)
  have draw := (dn.selected_iff.mp hit).1
  obtain ⟨e',parse,_,_,word⟩ := (drawn_iff _ _ _).mp draw
  rw [(stage.address r keep).upper] at parse
  have dec := got.decoded
  rw [callbackPairKept dn pair] at dec
  have eq : e = e' := Option.some.inj (dec.symm.trans parse)
  rw [eq,word]
  unfold Reveal.digit Reveal.atN
  rw [Nat.mul_comm 8]
  exact dn.output draw j

theorem KeptHead.markSource (head : KeptHead r)
    (f : Front x d w y u z a b) (k : Held a b s t)
    (got : DrawRead r (wireIndex l) (r.pair (wireIndex l)) v)
    (j : Fin ((layer (wireIndex l).val).plain + 9)) :
    readField r l j.val =
      (OwnerCodec.bytes (Reveal.lowerValue (r.revealAt l)
        (markAddr l (slot l j.val (rounds l - v.word j))))).toNat := by
  cases l with
  | ht0 =>
    have eq := ownerDigits f k (r := r) (v := v) got
    rw [eq]
    exact r.winningField j
  | ht1 =>
    have eq := head.stages.zero.upperDigits (r := r) (e := v) got j
    rw [head.readOne (show j.val < 22 from j.isLt),← eq]
    rfl
  | ht2 =>
    have eq := head.stages.one.upperDigits (r := r) (e := v) got j
    rw [head.readTwo (show j.val < 21 from j.isLt),← eq]
    rfl

#print axioms ownerDigits
#print axioms StageReturn.upperDigits
#print axioms KeptHead.markSource
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
