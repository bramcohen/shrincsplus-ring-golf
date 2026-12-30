import SignLogTreeLeafCode
import TopCall2752

/-! Statement and proofs; built by the lead before landing.

After the control area call at 0x5808 the leaf subroutine prologue runs seven steps and reaches the ready state at index zero. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem tree_start {s v : MachineState} (call : TopCall.Leaves 0x5808 s v)
    (zero : s.getReg .x11 = 0) :
    ∃ u, Steps image v 7 7 u ∧ TreeLeaf.Ready 24068 u 0 ∧
      RegsPreserved [.x3, .x4, .x5, .x10, .x11, .x26] v u ∧
      ∀ a, a ≠ 0x2008 → u.getMem a = v.getMem a :=
  TreeLeaf.start tree_leaf_code (call.pc.trans (by decide))
    ((call.regs .x11 (by decide)).trans zero)

#print axioms tree_start
end Alias29.U2752.SignerLog
