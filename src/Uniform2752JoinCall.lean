import TopHashReply
import SignLowerPacket

/-! Only the first 31 instructions of the HT3 tip window are shared
by all lower layers. Stop at their first HASH and retain the nonce. -/

namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire
open Signer (image)
open Signer.Scan.Attached (Layer)
open LowerFrames (tipPC)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000

private theorem lower_at (l : Layer) : CodeAt image (tipPC l) LowerFrames.Packet.code := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {l : Layer} {s : MachineState}

theorem TipReady.lower_call (h : TipReady s) (pc : s.pc = tipPC l) :
    Call image s (tipState s (tipPC l)) 30 (tipWords s) := by
  have block := lower_at l
  have prep : Steps image s 30 30 (tipState s (tipPC l)) := by
    have run := symRun_reloc tip rfl (CodeAt.sub block 0 30 (by decide)) s
      (pc.trans (BitVec.add_zero _).symm) h.valid
    rw [bv_reloc_off _ _ _ 120 (by simp [tip.res, E.eval])] at run
    exact run
  have mem : ∀ x ∈ tip.res.st.mem, 0x2000 ≤ (x.1.eval s).toNat ∧
      (x.1.eval s).toNat < 0x2040 ∧ x.1.eval s ≠ 0x2008 := by
    simp only [tip.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, h.src] <;> decide
  have f : Frame s (tipState s (tipPC l)) := by
    refine ⟨SymState.regsPreserved rfl s _, ?_, memEval_frame _ _ _ (fun x hx => (mem x hx).2.2.symm)⟩
    intro p hp
    apply memEval_frame
    intro x hx eq
    rw [eq] at hp
    have := mem x hx
    omega
  have ports := f.ports h.toPorts
  refine ⟨prep, (CodeAt.fetch_at block 30 0x73 rfl _ rfl).trans decode_ecall, ports, ?_, f⟩
  apply hashInput_eq_mkQuery _ 0x2000 1 le_rfl _ ports.src ports.bytes (by decide) (by decide)
  intro j hj
  simp only [tipState, SymState.toState_getMem, tip.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, h.src]
  interval_cases j <;> rfl

theorem lower_regs (l : Layer) (s : MachineState) :
    (tipState s (tipPC l)).getReg .x9 = tipHeader s ∧
    (tipState s (tipPC l)).getReg .x17 = nonce s := ⟨rfl,rfl⟩

#print axioms TipReady.lower_call
#print axioms lower_regs
end Alias29.U2752.TopHash
