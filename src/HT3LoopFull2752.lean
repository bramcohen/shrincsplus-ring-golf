import HT3LoopInput2752
import HT3LoopOrder2752

namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid completed read_congr)
open TopCombine (loc)
set_option maxRecDepth 7000
set_option maxHeartbeats 1250000

variable {im : Image} {b : Word} {s t : MachineState} {g : Layout}
variable {p m : Nat} {ys : Items} {c : ExecCost}

def budget (g : Layout) (fresh : Nat) := setup g + price g (comparisons g) fresh

structure Batch (im : Image) (b : Word) (g : Layout) (p m : Nat)
    (s t : MachineState) (ys : Items) (c : ExecCost) : Prop extends Result b g g.r t ys c where
  regs : RegsPreserved (TopCombine.scratch ++ changed) s t
  frame : Keep g (completed s g.f) t
  completeEq : read t (g.f+44) = g.a+32*g.r
  current : Current g t ys
  fresh : freshPtrs g ys = addresses g g.r c.blocks
  blocks : c.blocks ≤ g.cap
  steps : c.steps ≤ budget g c.blocks
  trace : ∃ u d, Steps im s (setup g) (setup g) u ∧
    History im b g p m g.r u [] t ys d ∧ c = (ExecCost.mk (setup g) (setup g) 0 0).add d

theorem Batch.unchanged (h : Batch im b g p m s t ys c) (z : Nat)
    (valid : Valid z) (pkt : z+4 ≤ 0x2000 ∨ 0x2060 ≤ z)
    (ne : z ≠ g.f+4) (saved : z ≠ g.f+44) (used : z ≠ g.f+52)
    (away : z < g.a ∨ g.d+4*g.cap ≤ z) : read t z = read s z :=
  (h.frame z valid pkt ne used away).trans (complete g s z valid saved)

theorem Post.toBatch {u : MachineState} (h : Input g p m s)
    (st : Steps im s (setup g) (setup g) u)
    (regs : RegsPreserved TopCombine.scratch s u)
    (mem : u.mem = (completed s g.f).mem)
    (out : Post im b g p m g.r (comparisons g) u [] t ys c) :
    Batch im b g p m s t ys ((ExecCost.mk (setup g) (setup g) 0 0).add c) := by
  have frame : Keep g (completed s g.f) t :=
    fun z valid pkt ne used away => (out.frame z valid pkt ne used away).trans (read_congr mem _)
  refine ⟨⟨out.pc,out.cursor,out.mode,out.used,out.output,out.size,
    by simpa only [ExecCost.add,Nat.zero_add] using out.endEq,
    by have := out.cycles; simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; rw [out.calls]⟩,
    regs.trans out.regs (by decide) (by decide),frame,?_,out.trace.current,
    by simp only [ExecCost.add,Nat.zero_add]; exact out.trace.order le_rfl,
    by simp only [ExecCost.add,Nat.zero_add]; exact out.blocks,
    by simp only [ExecCost.add,Nat.zero_add,budget]; exact Nat.add_le_add_left out.bound _,
    u,c,st,out.trace,rfl⟩
  have := h.parent.1; have := h.parent.2.2; have := g.frame.2.1; have := g.frame.2.2
  have := g.children.2; have := g.slots.2; have := g.array.2
  exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)).trans
    h.initial.data.complete

theorem full (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Input g p m s) :
    ∃ ideal : OracleComp HashSpec Items,
      SimRun im s ideal (budget g g.cap) (Batch im b g p m s) := by
  obtain ⟨u,st,regs,mem,ideal,sim⟩ := begin_batch code pc h
  refine ⟨ideal,(SimRun.steps_then st sim).conseq le_rfl ?_⟩
  rintro t ys _ ⟨c,out,_,rfl⟩ _
  exact out.toBatch h st regs mem

theorem keygen (pc : s.pc = 0x15f8) (h : Input g p m s) :
    ∃ ideal : OracleComp HashSpec Items,
      SimRun Keygen.Image2752.image s ideal (budget g g.cap)
        (Batch Keygen.Image2752.image 0x1148 g p m s) := full Matched.keygen pc h

theorem signer (pc : s.pc = 0x5cb8) (h : Input g p m s) :
    ∃ ideal : OracleComp HashSpec Items,
      SimRun Signer.image s ideal (budget g g.cap)
        (Batch Signer.image 0x5808 g p m s) := full Matched.signer pc h

#print axioms Batch.unchanged
#print axioms full
#print axioms keygen
#print axioms signer
end Alias29.U2752.HT3.Loop
