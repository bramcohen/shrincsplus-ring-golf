import SignLogRetainedTable2752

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

#print axioms CreationTable.joined
#print axioms CreationTable.selected
#print axioms Front.selectedOfRecords
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
