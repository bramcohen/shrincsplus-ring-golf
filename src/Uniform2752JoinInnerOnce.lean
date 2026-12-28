import Uniform2752JoinCheckFull

/-! Resume a saved partner directly, or run the actual child request
and return through the six instructions at the resume label. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPackets (header)
open Uniform2752.Trees (Shape)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open JoinNode (Node Match)
open JoinAction (slots)
open TopBatch.Next (Layout)
open TopBatch (w read)
open JoinLoop (fieldNat)
open Signer.Scan.RingRows (Run)
open TopSeek (loc field)
open LowerFrames (seekPC count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {j cycles : Nat}

theorem inner_once (z : InnerFrame plan a q s T f j)
    (saved : AllSaved plan a q s T f) (cov : Covered s a) (mode : ModeZero a s)
    (pc : AtSeek s a j) (children : Deeper a q T f j)
    (free : delivered s a j < capacity a j) (space : TopSeek.full s = false) :
    Once a q T f j plan s := by
  have lo := z.low
  have high := z.high
  have := count_le a
  have hi : j < count a := by omega
  have frame := pc.2
  have kids : field s 16 = w (base (2*j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [heap_field frame (by omega),z.fixed.kids,TopBatch.small (by unfold base;omega)]
  have reg : (s.getReg .x4).toNat = base j := by rw [frame,TopBatch.small (by unfold base;omega)]
  have pre := (parked_iff reg (by unfold base;omega) (by unfold base;omega)).mp z.parked
  have ctl := z.fixed.at_frame frame mode.root mode.mode mode.ports lo hi z.tree
  obtain ⟨step,cur⟩ := frame_cursor hi frame
  obtain ⟨drawn,other⟩ := pick_frames kids step.symm
  have dx := ((saved (2*j) (by omega) (by omega)).state.expose.available
    (n := 0) (by omega) (Nat.zero_le _)).base
  have py := ((saved (2*j+1) (by omega) high).state.expose.available
    (n := 0) high (Nat.zero_le _)).base
  rw [z.left] at dx
  rw [z.right] at py
  have partner : (TopSeek.first s (TopSeek.other s)).toNat =
      JoinPick.partner (z.h.node.left.output z.u) (z.h.node.right.output z.v) (JoinLoop.fieldNat s 0) := by
    rw [(JoinPick.sides s).2,kids,next_frame,JoinPick.partner]
    split
    · exact py
    · exact dx
  have st := pre.cursor
  rw [← partner,← z.idx.cap] at st
  obtain ⟨t,k,path,keep,choice⟩ := JoinPick.lazy_open (LowerFrames.site a) pc.1
    (by rw [frame];exact heap_span (by omega)) (.inr ⟨space,ctl.internal⟩)
    (by rw [TopSeek.batch,mode.mode];rfl) st
  rcases choice with ⟨off,here,child⟩ | ⟨live,here,row⟩
  · obtain ⟨p,u,n,run,stop | ⟨len,pos,zero,need,back,addr⟩⟩ :=
      ask saved cov mode (by omega) high children (cur.trans off) path keep
        ⟨here,child.trans drawn⟩
    · exact ⟨p,u,n,run.lower (Nat.le_succ _),.inl (.inl stop)⟩
    · exact Once.prepend (run.lower (Nat.le_succ _)) len pos (back_to_parent run.saved run.covered (run.mode mode) lo
        high (by rw [len];exact free) zero need back addr)
  · have seen := cov j (by omega) high
    rw [drawsAt,cur,if_neg live] at seen
    exact z.execute saved cov mode free path keep (here.trans frame) row seen

#print axioms inner_once
end
end Alias29.U2752.JoinSweep
