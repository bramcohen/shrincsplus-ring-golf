import TopSeekDispatch

/-! A nonroot internal node in lazy mode with no pending partner.
Both sides return to seek with the chosen child as the new frame. -/
namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {im : Image} {b p x i : Word} {s : MachineState}

/-- Select either child using the STEP low bit. The current frame must
have space, but the child fields are only read by the next seek. -/
theorem descend_child (c : CodeAt im b code) (pc : s.pc = b)
    (ptr : s.getReg .x4 = p) (nr : p ≠ s.getReg .x6) (mode : s.getReg .x7 = 0)
    (span : Span p 64) (space : (word s p 4).ult (word s p 8) = true)
    (left : word s p 16 = x) (inner : x ≠ 0)
    (step : word s p 24 = i) (cursor : word s p 28 = 0) :
    ∃ t, Steps im s 18 18 t ∧ t.pc = b ∧ t.getReg .x4 = x + offset i ∧ Kept s t := by
  have rootTest : root s = false := by rw [root,ptr]; exact beq_eq_false_iff_ne.mpr nr
  have free : full s = false := by rw [full,field,field,ptr,space]; rfl
  have branch : tip s = false := by rw [tip,field,ptr,left]; exact beq_eq_false_iff_ne.mpr inner
  obtain ⟨u,visit,here,frame,keep⟩ := seek c pc (ptr.symm ▸ span)
  simp only [seekPC,seekCost,rootTest,free,branch,Bool.false_eq_true,if_false] at visit here
  have same (k : Nat) : field u k = word s p k := by
    rw [field,frame,ptr,word,word,MachineState.getMem,MachineState.getMem,keep.mem]
  obtain ⟨t,run,next,out⟩ := join c here (by rw [frame,ptr]; exact span)
  have empty : live u = false := by rw [live,same,cursor]; rfl
  have lazy : batch u = false := by rw [batch,keep.regs _ (by decide),mode]; rfl
  have target := out.frame
  simp only [joinCost,joinPC,empty,lazy,Bool.false_eq_true,Bool.false_or,if_false]
    at run next target
  rw [draw,same,same,left,step] at target
  rw [loc,Nat.mul_zero,BitVec.add_zero] at next
  exact ⟨t,visit.trans run,next,target,keep.trans out.toKept⟩

end Alias29.U2752.TopSeek
