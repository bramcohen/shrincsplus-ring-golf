import SignLogRetainedTip2752

/-! See SignLogRetainedTip2752.md. -/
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
open Alias29.U2752.LogHeap.Logical (Heap Inputs TipAt tipLeaf tipAnswerH tipWordsH tipHeaderH)
open Attached.Route.HeadTrail (nonces)

def Retained.tipRead (r : Retained x d w z s i) (l : Layer) (before : MachineState)
    (I : Inputs) (H : Heap) : Prop :=
  (∃ st calls, Builder x.h l before st calls ∧ Shared l I st) ∧
  I.tree = Verifier.DrawEntry.tree r.a (wireIndex l) ∧
  tipLeaf l H = Verifier.DrawEntry.leaf r.a (wireIndex l) ∧
  (∃ b, TipAt l I H b) ∧
  (r.wire.leafNonce (wireIndex l)).val = H.top.recs.length ∧
  r.tipCell l = Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.high l (tipAnswerH l I x.h H) ++ (tipAnswerH l I x.h H).extractLsb' 0 64

theorem Retained.leafAt (r : Retained x d w z s i) (l : Layer) :
    Verifier.DrawEntry.leaf r.a (wireIndex l) = Attached.Route.row x.p l := by
  unfold Verifier.DrawEntry.leaf Verifier.RingDigits.positions
  rw [r.place]
  cases l <;> rfl

theorem KeptHead.tip (head : KeptHead r) (l : Layer)
    (stage : StageReturn x d l before (r.pr.first (lower l)))
    (pick : Picked x.p l (r.pr.pairs (lower l)) (r.pr.first (lower l))) :
    ∃ I H, r.tipRead l before I H := by
  obtain ⟨I,G,st,calls,build,shared,_,tree,arc,_,v,hit,view⟩ := stage.archive
  obtain ⟨H,b,leaf,tip,nonce,value⟩ := arc.selectTip hit view pick
  have nn : nonces r.pr (wireIndex l) = Lower.nonce (r.pr.first (lower l))
      (Lower.chosen (lower l) (Attached.Route.row x.p l) 0 (r.pr.pairs (lower l))) := by cases l <;> rfl
  exact ⟨I,H,⟨st,calls,build,shared⟩,BitVec.eq_of_toNat_eq (tree.trans (stage.treeNumberEq r).symm),
    leaf.trans (r.leafAt l).symm,⟨b,tip⟩,
    (head.nonce _).trans ((congrArg BitVec.toNat nn).trans nonce),value⟩

def Retained.lowerStart (r : Retained x d w z s i) : Layer → MachineState
  | .ht0 => r.pr.call0
  | .ht1 => r.pr.call1
  | .ht2 => r.pr.call2

theorem KeptHead.tipRead (head : KeptHead r) (l : Layer) :
    ∃ I H, r.tipRead l (r.lowerStart l) I H := by
  cases l with
  | ht0 => exact head.tip .ht0 head.stages.zero head.stages.pickZero
  | ht1 => exact head.tip .ht1 head.stages.one head.stages.pickOne
  | ht2 => exact head.tip .ht2 head.stages.two head.stages.pickTwo

#print axioms Retained.tipRead
#print axioms Retained.lowerStart

#print axioms Retained.leafAt
#print axioms KeptHead.tip
#print axioms KeptHead.tipRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
