import SignLogRetainedEdges2752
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

def Retained.dirAt (r : Retained x d w z s i) (l : Fin 4) :=
  leafIndex l (leafWord r.a l) >>> (1:ℕ)

def Retained.endpoint (r : Retained x d w z s i) (R : Fin 5 → ℕ → BitVec 128) (g : Fin 5) :=
  R g (repeats (profileIndex r.a) g)

structure CreationTable (r : Retained x d w z s i) where
  C : Fin 4 → MachineState
  R : Fin 5 → ℕ → BitVec 128
  A : Table
  M : Table
  Y : Fin 4 → PairWrite.Ends
  head : KeptHead r
  rootWords : RootWordsAt x.roots x.old
  base : C 0 = s
  upper : ∀ l : Fin 4, l ≠ 0 → ∃ (h : Tree) (out : MachineState), upperIndex h = l ∧
    CallbackAddress (C l) r.a (upperIndex h) ∧
    (C l).getMem 0x18f0 = (targetState r.pr (upperIndex h)).getMem 0x18f0 ∧
    Completed h (C l) out (x.h (Stores.UpperOffer.query h (C l))) ∧ Back h out 1
  rows : Rows x.h r.a r.wire A M
  fit : Verifier.RootWords.Fits (rowPair r.a A M 0).1 ∧
    Verifier.RootWords.Fits (rowPair r.a A M 0).2
  ownerStart : PathMerge.parent (x.h (Verifier.OwnerRoot.request
    (payloadAt r.a (rowPair r.a A M 0) fit))) = R 0 0
  matchesAt : ∀ g, MatchedAt r g (R g)
  owner : OwnerMade r (R 0) (Verifier.OwnerRoot.location r.a).val (Verifier.LoadedPath.direction r.a)
  ownerPair : rawPair r 0 (R 0) (Verifier.LoadedPath.direction r.a)
    (repeats (profileIndex r.a) 0) = callbackPair (C 0)
  columns : ∀ l v, DrawRead r l (callbackPair (C l)) v → Columns x.h r.a r.wire l v (Y l)
  leaves : ∀ l : Fin 4, Verifier.TreeHead.result x.h (profileIndex r.a) l (leafWord r.a l)
    (Verifier.DrawEntry.tree r.a l) (r.tipAt Y l) (BitVec.ofNat 128 (labels r.pr l)) = R l.succ 0
  trees : ∀ l : Fin 4, TreeMade r l.succ (R l.succ) (treeKind l) (Verifier.DrawEntry.tree r.a l)
    (r.dirAt l) (BitVec.ofNat 64 (shallow (profileIndex r.a) l + 1))
  nextPair : ∀ j : Fin 3, rawPair r j.succ.castSucc (R j.succ.castSucc) (r.dirAt j.castSucc)
    (repeats (profileIndex r.a) j.succ.castSucc) = callbackPair (C j.succ)
  last : r.endpoint R 4 = x.along.setWidth 128

theorem CreationTable.draws (c : CreationTable r) (f : Front x d w y u z a b) (k : Held a b s t)
    (l : Fin 4) : ∃ v, DrawRead r l (callbackPair (c.C l)) v := by
  by_cases zero : l = 0
  · subst l
    rw [c.base]
    exact c.head.ownerDraw f k
  · obtain ⟨h,out,eq,addr,target,done,hit⟩ := c.upper l zero
    subst l
    exact c.head.upperDraw addr target done hit

theorem CreationTable.climb (c : CreationTable r) :
    Verifier.Reference.Selected.Owner x.h (profileIndex r.a) r.o
      (Verifier.OwnerRoot.location r.a).val (repeats (profileIndex r.a) 0)
      (start (profileIndex r.a) 0) (Verifier.LoadedPath.direction r.a)
      (c.R 0 0) (r.endpoint c.R 0) := by
  have climb := c.owner.suffix (m := 0) (n := repeats (profileIndex r.a) 0)
    (j := start (profileIndex r.a) 0) (c.matchesAt 0) (Nat.zero_add _) (fun _ => rfl)
  rw [BitVec.ushiftRight_zero] at climb
  exact climb

theorem CreationTable.path (c : CreationTable r) (l : Fin 4) :
    Edges x.h (profileIndex r.a) r.o l (leafWord r.a l) (Verifier.DrawEntry.tree r.a l)
      (r.tipAt c.Y l) (BitVec.ofNat 128 (labels r.pr l)) (r.endpoint c.R l.succ) := by
  have fold := (c.trees l).suffix (m := 0) (n := repeats (profileIndex r.a) l.succ)
    (j := start (profileIndex r.a) l.succ) (c.matchesAt l.succ) (Nat.zero_add _) (fun _ => rfl)
  rw [BitVec.ushiftRight_zero,show BitVec.ofNat 64 0 = (0 : Word) by rfl,
    BitVec.add_zero] at fold
  rw [Edges,c.leaves l]
  exact fold

#print axioms Retained.tipAt
#print axioms Retained.dirAt
#print axioms Retained.endpoint

#print axioms CreationTable.draws
#print axioms CreationTable.climb
#print axioms CreationTable.path
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
