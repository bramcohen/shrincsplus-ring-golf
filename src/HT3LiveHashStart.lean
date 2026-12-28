import TopHashStore

/-! Statement and proofs; built by the lead before landing.

A hash frame that keeps the frame register and the memory above the frame area keeps the start word of the
frame. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState}

theorem Frame.start_eq (f : TopHash.Frame s t) (low : 0x2060 ≤ (s.getReg .x4).toNat) :
    TopHash.start t = TopHash.start s := by
  unfold TopHash.start
  rw [f.regs .x4 (by decide),f.mem _ (.inr low)]

#print axioms Frame.start_eq
end Alias29.U2752.TopHash
