import Uniform2752JoinDrainStop

/-! Track both initial cursor addresses and the actual left-list miss transition. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (Kept Valid Row Outer leftMore rightMore pointed)
open TopBatch (w read small)
open RingRows (Run)
open JoinSweep (Plan vector normalized rootTest remainingPairs stepAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {d s t u : MachineState} {l : Layer} {p : Place} {h : Hash} {a : Plan}
  {x y m i j : Nat} {xs ys : List Nat}

theorem opened_at (g : Grid p l d) (start : Started l d s) :
    ∃ t, Steps image s 4 4 t ∧ Transfer s t ∧ Left l d t ∧ t.getReg .x29 = left d := by
  have child : TopCombine.child s = 0x92080 := by
    rw [TopCombine.child,start.node,start.heap.read_eq (by decide),g.child]
  obtain ⟨t,run,pc,k,h,base',a,b⟩ := TopCombine.enter_shared (flow l) start.pc
    (by rw [start.node]; unfold TopCombine.span; decide)
    (by rw [child]; unfold TopCombine.span; decide)
  rw [child,start.heap.read_eq (by decide)] at a b
  exact ⟨t,run,keep_transfer k,⟨⟨start.toState.keep k,h,base'.trans child,b⟩,pc,
    by rw [a]; exact g.rows.first⟩,a⟩

theorem row_at (g : Grid p l d) (r : Left l d s)
    (more : TopCombine.leftMore s = true) :
    ∃ t, Steps image s 2 2 t ∧ Transfer s t ∧ Inner l d t ∧
      t.getReg .x29 = s.getReg .x29 ∧ t.getReg .x31 = right d := by
  obtain ⟨t,run,pc,k,cur,q⟩ := TopCombine.begin_right_shared (flow l) r.pc more
    (by rw [r.kids]; unfold TopCombine.span; decide)
  rw [TopCombine.leftMore,r.limit,BitVec.ult,decide_eq_true_eq] at more
  rw [r.kids,r.heap.read_eq (by decide)] at q
  refine ⟨t,run,keep_transfer k.toKept,⟨r.toColumn.keep k,pc,?_,?_⟩,cur,q⟩
  · rw [cur]
    exact ⟨r.rowPos,more⟩
  · rw [q]
    exact g.cols.first

theorem finish_empty (r : Left l d s) (last : leftMore s = false)
    (env : Environment l s) (pos : 0 < slots s) : Finish h p l s 0 := by
  have done := TopCombine.end_left_shared (flow l) r.pc last
  have root := r.node.trans r.root.symm
  obtain ⟨t,run,pc,mem⟩ : ∃ t, Steps image s 2 2 t ∧ t.pc = (parent l).pc 55 ∧
      t = s.setPC ((parent l).pc 55) := by
    have jump := OwnerBatch.root_miss (.lower (LowerFrames.site l))
      (s := s.setPC (atPC l 351)) OwnerLoop.at_filter root
    refine ⟨_,done.trans jump,?_,?_⟩
    all_goals cases l <;> rfl
  have ne : t.pc ≠ (parent l).base := by rw [pc]; cases l <;> decide
  have tr : Transfer s t := by rw [mem]; exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  have stop : Stop p l t := ⟨by rw [mem];exact r.ctrl,.inl pc,
    fun eq => (ne eq).elim,fun eq => (ne eq).elim⟩
  obtain ⟨u,k,e,le,ok|again⟩ := act h (tr.env env) stop
  · exact ⟨t,0,u,k,Prefix.step run tr env pos,stop,.inr ⟨pc,rfl⟩,e,le,ok⟩
  · exact (ne again.1.atOffer).elim

#print axioms finish_empty

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
