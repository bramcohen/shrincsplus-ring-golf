import SignLogCapLowerVisit2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.TopSeek.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeap.Meter (free_visit)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t : MachineState}

theorem dispatch (pc : s.pc = LowerFrames.seekPC l) (span : Span (s.getReg .x4) 64)
    (deep : s.getReg .x4 ≠ s.getReg .x6) (space : full s = false)
    (join : tip s = false) (mode : s.getReg .x7 = 0) :
    ∃ t, Steps SignerLog.image s (if live s then 15 else 18) (if live s then 15 else 18) t ∧
      t.pc = loc (LowerFrames.seekPC l) (if live s then 24 else 0) ∧ Children s t := by
  obtain ⟨u,run,here,ptr,keep⟩ := free_visit pc span deep space
  rw [if_neg (by simp [join])] at here
  obtain ⟨t,back,next,outcome⟩ := (window l).join here (ptr.symm ▸ span)
  have same (i : ℕ) : field u i = field s i := by
    simp only [field,word,ptr,MachineState.getMem,keep.mem]
  have drawEq : draw u = draw s := by rw [draw,draw,same,same]
  have otherEq : other u = other s := by rw [other,other,same,same]
  have liveEq : live u = live s := by rw [live,live,same]
  have batchEq : batch u = batch s := by rw [batch,batch,keep.regs .x7 (by decide)]
  have off : batch s = false := by simp [batch,mode]
  have node := outcome.frame
  rw [liveEq,batchEq,ptr,drawEq] at node
  simp only [joinPC,liveEq,batchEq,off,Bool.false_eq_true,if_false] at next
  have all := run.trans back
  simp only [joinCost,liveEq,batchEq,off,Bool.false_eq_true,if_false] at all
  have price : 6 + (if live s then 9 else 12) = if live s then 15 else 18 := by
    split <;> rfl
  rw [price] at all
  exact ⟨t,all,next,keep.trans outcome.toKept,node,outcome.drawn.trans drawEq,
    outcome.partner.trans otherEq,outcome.step.trans (same 24),
    outcome.bit.trans (congrArg side (same 24)),outcome.cursor.trans (same 28)⟩

#print axioms dispatch
end Alias29.U2752.TopSeek.Deep
