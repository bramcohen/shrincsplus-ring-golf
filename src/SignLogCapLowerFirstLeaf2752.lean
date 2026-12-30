import SignLogCapLowerInitial2752
import SignLogCapLowerSaved2752
import SignLogHeapTip2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open LowerFrames (count cut addr seekPC)
open OwnerMatched.Meter (pending resumed)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

variable {l : Layer} {s t : MachineState}

theorem tip_ready (first : First l s t) : TopHash.TipReady t := by
  have hi : cut l < count l := by cases l <;> decide
  have frame : TopHash.Span (t.getReg .x4) 64 := by
    rw [first.frame]; exact (frame_low hi).1
  have triple : TopHash.triple t = 0x80000 := by
    refine (TopSeek.word_eq_getWord32 frame.align t 40).trans
      ((congrArg (BitVec.zeroExtend 64) first.triple).trans rfl)
  refine ⟨⟨first.mode,first.packet,first.size,first.output,first.radix⟩,frame,?_⟩
  rw [triple]
  constructor <;> decide

theorem first_leaf (h : Hash) (first : First l s t) :
    ∃ u v, FixedSegment SignerLog.image h (fun x => x = u) t (Tip.blocks l) 103 ∧
      Tip.Draw.Reduced h l t v ∧
      OwnerMatched.Scanned (seekPC l) (Tip.matched l) (resumed l (pending l v)) u 0 ∧
      u.pc = TopSeek.loc (seekPC l) 18 ∧ u.getReg .x26 = 0 := by
  obtain ⟨table,parent⟩ := initial_table first.frame
    (first.read (cut l) (by cases l <;> decide) (by cases l <;> decide))
    (first.read (cut l / 2) (by cases l <;> decide) (by cases l <;> decide))
  have deep : TopHash.parent t ≠ t.getReg .x6 := by
    rw [parent,first.root]; cases l <;> decide
  obtain ⟨u,v,path,out,scan⟩ := OwnerMatched.Meter.leaf_deep h first.pc (tip_ready first)
    table first.batch deep
  have zero : (resumed l (pending l v)).getReg .x7 = 0 :=
    (out.frame.regs .x7 (by decide)).trans first.batch
  refine ⟨u,v,path,out,scan,by rw [scan.pc,OwnerMatched.destination,zero,if_pos rfl],?_⟩
  obtain ⟨_,found,flag,_⟩ := scan.scan
  rcases found with ⟨_,same,_⟩|⟨i,hi,_⟩
  · exact flag.trans (same.trans ((out.frame.regs .x26 (by decide)).trans first.saved))
  · omega

#print axioms tip_ready
#print axioms first_leaf
end Alias29.U2752.LogHeap.Meter
