import SignLogRetainedLeafRun2752

/-! See SignLogRetainedTriple2752.md. -/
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
open Attached.Route.LowerCall (Tip)
open Attached.Route.HeadTrail (nonces)
open Verifier.Leaf (Packet)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
variable {I : Inputs} {H : Heap} {P : Packet} {Y : Fin 4 → PairWrite.Ends}

def Retained.tipAt (r : Retained x d w z s i) (Y : Fin 4 → PairWrite.Ends) (l : Fin 4) :=
  (LeafAnswer.node l (evalWithAnswerFn x.h (tipPacket r.a r.wire l (Y l)).run)).extractLsb' 0 128

theorem Retained.tipOfTriple (read : r.tipRead l before I H)
    (triple : TripleAt I (tipPacket r.a r.wire (wireIndex l) (Y (wireIndex l)))) :
    r.tipAt Y (wireIndex l) = r.tipCell l := by
  obtain ⟨_,tree,leaf,⟨b,a⟩,nonce,value⟩ := read
  rw [Retained.tipAt,triple.answer a rfl leaf nonce tree x.h,tipReduction,value]

def Retained.triples (r : Retained x d w z s i) (Y : Fin 4 → PairWrite.Ends) : Prop :=
  ∀ l : Layer, ∀ I st calls, Builder x.h l (r.lowerStart l) st calls → Shared l I st →
    TripleAt I (tipPacket r.a r.wire (wireIndex l) (Y (wireIndex l)))

theorem KeptHead.fromTriples (head : KeptHead r) (tri : r.triples Y) (l : Layer) :
    r.tipAt Y (wireIndex l) = r.tipCell l := by
  obtain ⟨I,H,read⟩ := head.tipRead l
  obtain ⟨st,calls,build,shared⟩ := read.1
  exact Retained.tipOfTriple read (tri l I st calls build shared)

#print axioms Retained.tipAt
#print axioms Retained.triples

#print axioms Retained.tipOfTriple
#print axioms KeptHead.fromTriples
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
