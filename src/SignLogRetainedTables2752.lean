import SignLogRetainedEnds2752

/-! See SignLogRetainedEnds2752.md. -/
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
open Alias29.U2752.LogHeap.Logical (leaves source)
open Alias29.U2752.LogHeap.Logical.Traverse (routeBound)
open LowerLeaf (Batch ResultLeaf seedWords)
open LeafMark (endpointAddr)
variable {h : Hash} {g j f k : ℕ} {seed : BitVec 128} {tree : Word}
open LowerLeaf (chains digits leaf_entry via_agree CAgree)
variable {ys : PairWrite.Ends}

def Retained.common (r : Retained x d w z s i) (l : Layer) (ys : PairWrite.Ends) : Prop :=
  CommonEnds l x.h (seedWords (r.lowerStart l)) ((r.lowerStart l).getReg .x11)
    (row x.p l / 12) (row x.p l % 12) ys

def Retained.lowerTables (r : Retained x d w z s i) (Y : Fin 4 → PairWrite.Ends) : Prop :=
  ∀ l, r.common l (Y (wireIndex l))

theorem KeptHead.common (head : KeptHead r) (l : Layer) : ∃ ys, r.common l ys := by
  obtain ⟨I,H,read⟩ := head.tipRead l
  obtain ⟨st,calls,build,shared⟩ := read.1
  obtain ⟨a,b,res,_⟩ := build.result shared (routeBound x.p l)
  exact commonTable res

theorem KeptHead.tables (head : KeptHead r) (top : PairWrite.Ends) :
    ∃ Y : Fin 4 → PairWrite.Ends, r.lowerTables Y ∧ Y 3 = top := by
  obtain ⟨y0,h0⟩ := head.common .ht0
  obtain ⟨y1,h1⟩ := head.common .ht1
  obtain ⟨y2,h2⟩ := head.common .ht2
  refine ⟨fun l => match l.val with | 0 => y0 | 1 => y1 | 2 => y2 | _ => top,?_,rfl⟩
  intro l
  cases l with
  | ht0 => exact h0
  | ht1 => exact h1
  | ht2 => exact h2

theorem Retained.lowerTables.exports (low : r.lowerTables Y) : r.exports Y := by
  intro l a b res
  obtain ⟨u,v,st,mem,ac,via,out⟩ := res.trace
  have all := low l a b res u v st mem ac via
  exact ⟨v,out,all.last⟩

theorem KeptHead.tipTable (head : KeptHead r) (low : r.lowerTables Y) (l : Layer) :
    r.tipAt Y (wireIndex l) = r.tipCell l :=
  head.fromTriples (Retained.triplesOfExports low.exports) l

#print axioms Retained.common
#print axioms Retained.lowerTables

#print axioms KeptHead.common
#print axioms KeptHead.tables
#print axioms Retained.lowerTables.exports
#print axioms KeptHead.tipTable
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
