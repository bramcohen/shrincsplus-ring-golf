import SignLogRetainedBatch2752

/-! See SignLogRetainedBatch2752.md. -/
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
open Verifier.Leaf (Packet)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
variable {I : Inputs} {H : Heap} {P : Packet} {Y : Fin 4 → PairWrite.Ends}
open Alias29.U2752.LogHeap.Logical (leaves source)
open Alias29.U2752.LogHeap.Logical.Traverse (routeBound)
open LowerLeaf (Batch ResultLeaf seedWords)
open LeafMark (endpointAddr)
variable {h : Hash} {g j f k : ℕ} {seed : BitVec 128} {tree : Word}

structure EndRead (v : MachineState) (j : ℕ) (X : PairWrite.Node) : Prop where
  low : v.getMem (endpointAddr j) = X.extractLsb' 0 64
  middle : v.getMem (endpointAddr j + 8) = X.extractLsb' 64 64
  high : v.getMem (endpointAddr j + 16) = HT3.word (PairWrite.high X)

def LastEnds (l : Layer) (v : MachineState) (ys : PairWrite.Ends) : Prop :=
  let j := Verifier.Leaf.first (wireIndex l)
  EndRead v j (ys j) ∧ EndRead v (j+1) (ys (j+1)) ∧ EndRead v (j+2) (ys (j+2))

def Retained.exports (r : Retained x d w z s i) (Y : Fin 4 → PairWrite.Ends) : Prop :=
  ∀ l : Layer, ∀ a b,
    ResultLeaf l x.h a b (seedWords (r.lowerStart l)) ((r.lowerStart l).getReg .x11)
      (Attached.Route.row x.p l / 12) (Attached.Route.row x.p l % 12) →
    ∃ v, LowerLeaf.Dispatched l v b (Attached.Route.row x.p l / 12) (Attached.Route.row x.p l % 12) ∧
      LastEnds l v (Y (wireIndex l))

theorem LastEnds.packet {v : MachineState} (ends : LastEnds l v (Y (wireIndex l)))
    (read : ∀ k, k < 9 → I.triple (Attached.Route.row x.p l) k = v.getMem (LowerLeaf.source l k)) :
    TripleAt I (tipPacket r.a r.wire (wireIndex l) (Y (wireIndex l))) := by
  obtain ⟨a,b,c⟩ := ends
  unfold TripleAt
  dsimp only [tipPacket]
  rw [r.leafAt l]
  refine ⟨(read 0 (by decide)).trans ?_,(read 1 (by decide)).trans ?_,
    (read 2 (by decide)).trans ?_,(read 3 (by decide)).trans ?_,
    (read 4 (by decide)).trans ?_,(read 5 (by decide)).trans ?_,
    (read 6 (by decide)).trans ?_,(read 7 (by decide)).trans ?_,
    (read 8 (by decide)).trans ?_⟩
  · cases l <;> exact a.low
  · cases l <;> exact a.middle
  · cases l <;> exact a.high
  · cases l <;> exact b.low
  · cases l <;> exact b.middle
  · cases l <;> exact b.high
  · cases l <;> exact c.low
  · cases l <;> exact c.middle
  · cases l <;> exact c.high

theorem Retained.triplesOfExports (e : r.exports Y) : r.triples Y := by
  intro l I st calls q shared
  obtain ⟨a,b,res,eq⟩ := q.result shared (routeBound x.p l)
  obtain ⟨v,disp,ends⟩ := e l a b res
  apply LastEnds.packet (v := v) ends
  intro k hk
  exact (eq k hk).trans (disp.output.words k hk)

#print axioms EndRead
#print axioms LastEnds
#print axioms Retained.exports

#print axioms LastEnds.packet
#print axioms Retained.triplesOfExports
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
