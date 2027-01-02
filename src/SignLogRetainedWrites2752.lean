import SignLogRetainedTable2752

noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false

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

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem CreationTable.joined (c : CreationTable r) (f : Front x d w y u z a b)
    (launch : Launch x d w) (k : Held a b s t) :
    ∃ D : (l : Fin 4) → Draw.Entry l.val,
      Joined x.h r.a r.wire (CapIssue.packetKey x.h x.roots) r.o r.pair
        D (r.nodes 0 0) (r.endpoint r.nodes 0) (r.tipAt c.Y) (fun l => r.endpoint r.nodes l.succ)
        (labels r.pr) (x.across.setWidth 128) := by
  choose D reads using c.draws f k
  obtain ⟨bound,field,mark,low,key⟩ := r.terminal f launch k x.rootWords (r.last launch)
  obtain ⟨last,initial⟩ := MatchedAt.handoffRead (l := 0) (c.matchesAt 0)
    (Verifier.LoadedPath.direction r.a)
  refine ⟨D,(c.rows.first (rowFit (r := r) c.rows)).trans c.ownerStart,c.climb,last,initial.trans r.ownerPair,
    ?_,c.path,?_,?_,bound,field,mark,low,key⟩
  · intro l
    have got := reads l
    exact c.head.win got.decoded got.covered got.carry (c.columns l _ got)
  · intro j
    exact (MatchedAt.handoffRead (l := j.succ) (c.matchesAt j.succ.castSucc)
      (r.dirAt j.castSucc)).1
  · intro j
    exact (MatchedAt.handoffRead (l := j.succ) (c.matchesAt j.succ.castSucc)
      (r.dirAt j.castSucc)).2.trans (c.head.nextPair j)

theorem CreationTable.selected (c : CreationTable r) (f : Front x d w y u z a b)
    (launch : Launch x d w) (k : Held a b s t) :
    CapIssue.SelectedAt x.entry x.h x.m (CapIssue.packetKey x.h x.roots) x.n i := by
  obtain ⟨D,join⟩ := c.joined f launch k
  exact CapIssue.selected_of_joined (a := r.a) (o := r.o) r.offer r.reply r.unique join

theorem Front.selectedOfRecords (f : Front x d w y u z a b) (launch : Launch x d w)
    (k : Held a b s t) (records : ∃ r : Retained x d w z s i, Nonempty (CreationTable r)) :
    CapIssue.SelectedAt x.entry x.h x.m (CapIssue.packetKey x.h x.roots) x.n i := by
  obtain ⟨r,⟨hist⟩⟩ := records
  exact hist.selected f launch k

structure WriteTable (r : Retained x d w z s i) where
  A : Table
  M : Table
  Y : Fin 4 → PairWrite.Ends
  head : KeptHead r
  rows : Rows x.h r.a r.wire A M
  ownerStart : PathMerge.parent (x.h (Verifier.OwnerRoot.request
    (payloadAt r.a (rowPair r.a A M 0) (rowFit (r := r) rows)))) = r.nodes 0 0
  ownerCompared : Compared r 0
  topCompared : Compared r 4
  ring : ∀ m, m < repeats (profileIndex r.a) 0 →
    let dir := Verifier.LoadedPath.direction r.a
    PairWriteAt x.h (mergeHeader 6 0 ((dir >>> m).toNat / 2) m)
      (BitVec.ofNat 64 (Verifier.OwnerRoot.location r.a).val)
      (rawPair r 0 (r.nodes 0) dir m) (r.nodes 0 (m+1))
  topColumns : ∀ v, DrawRead r 3 (r.pair 3) v → Columns x.h r.a r.wire 3 v (Y 3)
  lowerTables : r.lowerTables Y
  first : PairWriteAt x.h (mergeHeader 2 3 ((leafIndex 3 (leafWord r.a 3)).toNat / 2)
      (shallow (profileIndex r.a) 3)) (Verifier.DrawEntry.tree r.a 3)
      (Verifier.TreeHead.children 3 (leafWord r.a 3) (r.tipAt Y 3) (BitVec.ofNat 128 (labels r.pr 3)))
      (r.nodes 4 0)
  later : ∀ m, m < repeats (profileIndex r.a) 4 →
    PairWriteAt x.h (foldHeader (treeKind 3) (r.dirAt 3 >>> m)
      (BitVec.ofNat 64 (shallow (profileIndex r.a) 3 + 1) + BitVec.ofNat 64 m))
      (Verifier.DrawEntry.tree r.a 3) (rawPair r 4 (r.nodes 4) (r.dirAt 3) m)
      (r.nodes 4 (m+1))

def WriteTable.records (c : WriteTable r) (f : Front x d w y u z a b) (k : Held a b s t) : CreationTable r := by
  refine ⟨c.A,c.M,c.Y,c.head,c.rows,c.ownerStart,c.ownerCompared.matched,c.topCompared.matched,
    ?_,c.head.allColumns f k c.lowerTables c.topColumns,Retained.triplesOfExports c.lowerTables.exports,?_,?_⟩
  · intro m hm
    have got := pairParent (c.ring m hm)
    rw [mergeCircuit] at got
    exact got
  · let l : Fin 4 := 3
    have got := pairParent c.first
    have eq := mergeCircuit 2 l.val (Verifier.DrawEntry.tree r.a l).toNat
      ((leafIndex l (leafWord r.a l)).toNat / 2) (shallow (profileIndex r.a) l)
      (Verifier.TreeHead.children l (leafWord r.a l) (r.tipAt c.Y l) (BitVec.ofNat 128 (labels r.pr l)))
    rw [BitVec.ofNat_toNat] at eq
    unfold l at eq
    rw [eq] at got
    exact got.symm
  · intro m hm
    have got := pairParent (c.later m hm)
    rw [mergeFold] at got
    exact got

theorem WriteTable.selected (c : WriteTable r) (f : Front x d w y u z a b)
    (launch : Launch x d w) (k : Held a b s t) :
    CapIssue.SelectedAt x.entry x.h x.m (CapIssue.packetKey x.h x.roots) x.n i :=
  (c.records f k).selected f launch k

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
