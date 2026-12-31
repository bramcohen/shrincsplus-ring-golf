import SignLogCapLowerFirstFrame2752
import SignLogCapLowerDebit2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr seekPC)
open TopSeek (loc Span Kept)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {l : Layer} {s t u : MachineState}

private theorem span {i : Nat} (hi : i < count l) : Span (addr i) 64 :=
  ⟨(frame_low hi).1.align,(frame_low hi).1.hi⟩

theorem LeftReturn.up (a : LeftReturn l u) :
    ∃ v, Steps SignerLog.image u 6 6 v ∧ v.pc = loc (seekPC l) 24 ∧ Kept u v ∧
      v.getReg .x4 = addr (cut l/2) ∧ Bounds l (cut l+1) (cut l) 0 0 v := by
  have hi : cut l < count l := by cases l <;> decide
  have peer : cut l+1 < count l := by cases l <;> decide
  have sibling : u.getReg .x4 ^^^ 64 = addr (cut l+1) := by rw [a.node]; cases l <;> rfl
  obtain ⟨v,path,pos,same,ptr,draw,other,index,bit,cur⟩ :=
    (TopSeek.Deep.window l).resume a.pc (by rw [a.node]; exact span hi)
      (by rw [a.par]; exact span (l := l) (by omega)) (by rw [sibling]; exact span peer)
  rw [a.par] at ptr
  rw [a.node] at draw
  rw [sibling] at other cur
  rw [a.par,a.step] at index bit
  refine ⟨v,path,pos,same,ptr,peer,hi,by cases l <;> rfl,by cases l <;> decide,le_rfl,
    (same.regs .x7 (by decide)).trans a.mode,?_,?_,?_,?_,?_,?_,index,bit,?_⟩
  · rw [ptr,same.regs .x6 (by decide),a.root]
    cases l <;> decide
  · rw [ptr]; exact span (l := l) (by omega)
  · rw [other]; exact span peer
  · rw [draw]; exact span hi
  · rw [TopSeek.startAt,other,TopSeek.first,MachineState.getMem,same.mem]
    exact a.peer
  · rw [TopSeek.startAt,draw,TopSeek.first,MachineState.getMem,same.mem]
    exact a.draw
  · rw [cur,a.peer,record,show LowerFrames.w (32*0) = 0#64 from rfl,BitVec.add_zero]

#print axioms LeftReturn.up
end Alias29.U2752.LogHeap.Meter
