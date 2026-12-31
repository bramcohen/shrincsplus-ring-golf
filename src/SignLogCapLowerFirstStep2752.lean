import SignLogCapLowerFirstUp2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (cut seekPC addr)
open OwnerMatched.Meter (Effect)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t u : MachineState}

structure Advanced (l : Layer) (u t : MachineState) : Prop where
  pc : t.pc = seekPC l
  node : t.getReg .x4 = addr (cut l/2)
  step : TopSeek.field t 24 = 1
  cursor : TopSeek.field t 28 = 0
  regs : RegsPreserved (.x1 :: TopSeek.scratch) u t
  keep : ∀ a, a ≠ addr (cut l/2) + 24 → t.getMem a = u.getMem a

theorem LeftReturn.advance (a : LeftReturn l u) :
    ∃ t, Steps SignerLog.image u 24 24 t ∧ Advanced l u t := by
  obtain ⟨v,path,pos,same,ptr,r⟩ := a.up
  obtain ⟨t,i,go,bound,_,_,out⟩ := r.debit pos
  have z : i = 0 := by change 0 + i ≤ 0 at bound; omega
  subst i
  rcases out with ⟨_,pc,changed⟩ | ⟨bad,_⟩
  case inr => omega
  have mem := changed.stored
  rw [TopSeek.incWord,TopSeek.stateAddr,ptr,r.index] at mem
  have node := changed.frame.trans ptr
  refine ⟨t,path.trans go,pc,node,?_,?_,?_,?_⟩
  · rw [TopSeek.field,node]
    change (extractWord32 (t.getMem (addr (cut l/2) + 24)) 0).zeroExtend 64 = _
    rw [mem,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
    rfl
  · rw [TopSeek.field,node]
    change (extractWord32 (t.getMem (addr (cut l/2) + 24)) 1).zeroExtend 64 = _
    rw [mem,(WordMem.extractWord32_replaceWord32_same _ _).2]
    rfl
  · intro x hx
    exact (changed.regs x hx).trans (same.regs x (fun m => hx (List.mem_cons_of_mem _ m)))
  · intro x ne
    rw [changed.keep _ (by rw [TopSeek.stateAddr,ptr]; exact ne),MachineState.getMem,same.mem]
    rfl

#print axioms LeftReturn.advance
end Alias29.U2752.LogHeap.Meter
