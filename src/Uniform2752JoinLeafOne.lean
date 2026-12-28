import Uniform2752JoinReadyLeaf

/-! Execute one real leaf request in mode zero. The new record is
written to END, the old labels remain zero, and x4 stays at this tip. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore
open JoinNode (Node)
open Uniform2752.JoinClean (scan)
open JoinSweep (Saved Move buffer)
open LowerFrames (capacity)
open LowerFrames (seekPC)
open TopBatch (w read small)
open TopHash (start slot)
open LowerFrames (base)
open TopSeek (loc)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {s : MachineState} {n j : Nat} {l : Layer} {T : Tree} {f : Tree.Prepare} {q : Hash}

theorem leaf_one {x : Word} (hl : T.layer = layer l)
    (shape : fits T.layer j (.leaf (capacity l j)) = true)
    (h : Node T f (JoinWrite.table q) j (.leaf (capacity l j)))
    (lo : 2 ≤ j) (cut : LowerFrames.count l/2 ≤ j) (hi : j < LowerFrames.count l)
    (room : n < capacity l j)
    (frame : Metadata s l j n (T.producer j) x) (early : x.toNat+72 ≤ base j)
    (triple : TripleAt s x (firstBody f q j n))
    (data : JoinBand.Stored s (JoinSweep.start l j) 1 ((scan T f).read (table q) j)
      (entries T f q j n))
    (pc : s.pc = seekPC l) (cur : Focus s j) (mode : s.getReg .x7 = 0) :
    ∃ t, Run q s t (blocks l) ∧ t.pc = loc (seekPC l) 18 ∧
      JoinPick.Stable s t (JoinSweep.start l j) (capacity l j) ∧
      (TopHash.slot t).toNat = JoinSweep.start l j+32*(n+1) ∧
      JoinBand.Stored t (JoinSweep.start l j) 1 ((scan T f).read (table q) j)
        (entries T f q j (n+1)) := by
  obtain ⟨lay,buf⟩ := frame.layout cur lo hi triple.span early
  obtain ⟨pos,first,count,ptr⟩ := frame.pointers cur hi
  have len : (entries T f q j n).length = n := by rw [entries,List.length_map,List.length_range]
  obtain ⟨prior,labels⟩ := (records_iff pos).mp data
  rw [len] at labels
  have space := frame.table cur cut hi lay buf room
  have nf : TopSeek.full s = false := by
    have eq : TopSeek.field s 4 = TopHash.slot s := by
      change (extractWord32 (s.getMem (s.getReg .x4 + 0#64)) 1).zeroExtend 64 = _
      rw [BitVec.add_zero];rfl
    rw [TopSeek.full,eq,BitVec.ult,lay.limit,← count]
    simp [room]
  rw [← ptr] at triple
  have hd : (TopHash.header s).toNat = Uniform2752.JoinHeader.base (T.producer j) := by
    rw [TopHash.header,cur.frame,show w (base j)+32 = w (base j+32) from bv_ofNat_add _ _]
    exact frame.header
  obtain ⟨t,path,res,records⟩ := dispatch hl shape h.unique room pc lay.nonroot nf lay.leaf
    lay.ready space (triple.input hd frame.tree) prior
  refine ⟨t,path,?_,⟨res.base,res.regs,res.startEq,res.tree,?_⟩,?_,?_⟩
  · rw [res.pc,OwnerMatched.destination,mode,if_pos rfl]
  · intro z ok ne _ far
    exact res.keep z ok ne (by omega)
  · rw [← res.count,res.startEq,first]
  · apply (records_iff (res.startEq.trans pos)).mpr
    refine ⟨records,?_⟩
    rw [entries,List.length_map,List.length_range]
    exact labels.more space res

#print axioms leaf_one
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
