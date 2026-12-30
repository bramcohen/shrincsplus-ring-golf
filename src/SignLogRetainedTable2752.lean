import SignLogRetainedEdges2752
import SignLogRetainedTipRead2752
import SignLogLinkedRows2752

/-! See SignLogRetainedJoin2752.md. -/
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

def Retained.tipAt (r : Retained x d w z s i) (Y : Fin 4 → PairWrite.Ends) (l : Fin 4) :=
  (LeafAnswer.node l (evalWithAnswerFn x.h (tipPacket r.a r.wire l (Y l)).run)).extractLsb' 0 128

def Retained.endpoint (r : Retained x d w z s i) (R : Fin 5 → ℕ → BitVec 128) (g : Fin 5) :=
  R g (repeats (profileIndex r.a) g)

structure CreationTable (r : Retained x d w z s i) where
  A : Table
  M : Table
  Y : Fin 4 → PairWrite.Ends
  head : KeptHead r
  rows : Rows x.h r.a r.wire A M
  ownerStart : PathMerge.parent (x.h (Verifier.OwnerRoot.request
    (payloadAt r.a (rowPair r.a A M 0) (rowFit (r := r) rows)))) = r.nodes 0 0
  ownerMatches : MatchedAt r 0 (r.nodes 0)
  topMatches : MatchedAt r 4 (r.nodes 4)
  owner : OwnerMade r (r.nodes 0) (Verifier.OwnerRoot.location r.a).val (Verifier.LoadedPath.direction r.a)
  columns : ∀ l v, DrawRead r l (r.pair l) v → Columns x.h r.a r.wire l v (Y l)
  tips : ∀ l : Attached.Layer, r.tipAt Y (wireIndex l) = r.tipCell l
  topLeaf : Verifier.TreeHead.result x.h (profileIndex r.a) 3 (leafWord r.a 3)
    (Verifier.DrawEntry.tree r.a 3) (r.tipAt Y 3) (BitVec.ofNat 128 (labels r.pr 3)) = r.nodes 4 0
  topTree : TreeMade r 4 (r.nodes 4) (treeKind 3) (Verifier.DrawEntry.tree r.a 3)
    (r.dirAt 3) (BitVec.ofNat 64 (shallow (profileIndex r.a) 3 + 1))

theorem CreationTable.leaves (c : CreationTable r) : ∀ l : Fin 4,
    Verifier.TreeHead.result x.h (profileIndex r.a) l (leafWord r.a l)
      (Verifier.DrawEntry.tree r.a l) (r.tipAt c.Y l) (BitVec.ofNat 128 (labels r.pr l)) =
      r.nodes l.succ 0 := by
  have low (l : Attached.Layer) := c.head.firstLower l
  have eq (l : Attached.Layer) :
      Verifier.TreeHead.result x.h (profileIndex r.a) (wireIndex l) (leafWord r.a (wireIndex l))
        (Verifier.DrawEntry.tree r.a (wireIndex l)) (r.tipAt c.Y (wireIndex l))
        (BitVec.ofNat 128 (labels r.pr (wireIndex l))) = r.nodes (wireIndex l).succ 0 := by
    rw [c.tips]
    exact low l
  apply HeadTrail.four
  · exact eq .ht0
  · exact eq .ht1
  · exact eq .ht2
  · exact c.topLeaf

theorem CreationTable.trees (c : CreationTable r) : ∀ l : Fin 4, TreeMade r l.succ (r.nodes l.succ) (treeKind l) (Verifier.DrawEntry.tree r.a l)
    (r.dirAt l) (BitVec.ofNat 64 (shallow (profileIndex r.a) l + 1)) := c.head.allTrees c.topTree

theorem CreationTable.matchesAt (c : CreationTable r) : ∀ g, MatchedAt r g (r.nodes g) :=
  c.head.allMatched c.ownerMatches c.topMatches

theorem CreationTable.draws (c : CreationTable r) (f : Front x d w y u z a b) (k : Held a b s t)
    (l : Fin 4) : ∃ v, DrawRead r l (r.pair l) v :=
  c.head.draws f k l

theorem CreationTable.climb (c : CreationTable r) :
    Verifier.Reference.Selected.Owner x.h (profileIndex r.a) r.o
      (Verifier.OwnerRoot.location r.a).val (repeats (profileIndex r.a) 0)
      (start (profileIndex r.a) 0) (Verifier.LoadedPath.direction r.a)
      (r.nodes 0 0) (r.endpoint r.nodes 0) := by
  have climb := c.owner.suffix (m := 0) (n := repeats (profileIndex r.a) 0)
    (j := start (profileIndex r.a) 0) (c.matchesAt 0) (Nat.zero_add _) (fun _ => rfl)
  rw [BitVec.ushiftRight_zero] at climb
  exact climb

theorem CreationTable.path (c : CreationTable r) (l : Fin 4) :
    Edges x.h (profileIndex r.a) r.o l (leafWord r.a l) (Verifier.DrawEntry.tree r.a l)
      (r.tipAt c.Y l) (BitVec.ofNat 128 (labels r.pr l)) (r.endpoint r.nodes l.succ) := by
  have fold := (c.trees l).suffix (m := 0) (n := repeats (profileIndex r.a) l.succ)
    (j := start (profileIndex r.a) l.succ) (c.matchesAt l.succ) (Nat.zero_add _) (fun _ => rfl)
  rw [BitVec.ushiftRight_zero,show BitVec.ofNat 64 0 = (0 : Word) by rfl,
    BitVec.add_zero] at fold
  rw [Edges,c.leaves l]
  exact fold

#print axioms Retained.tipAt
#print axioms Retained.endpoint

#print axioms CreationTable.leaves
#print axioms CreationTable.trees
#print axioms CreationTable.matchesAt
#print axioms CreationTable.draws
#print axioms CreationTable.climb
#print axioms CreationTable.path
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
