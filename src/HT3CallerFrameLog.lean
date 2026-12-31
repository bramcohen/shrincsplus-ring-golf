import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

The caller frame of the HT3 launch keeps the failure-log count word at 0x58200. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem CallerFrame.log {s t : MachineState} (f : CallerFrame s t) :
    t.getMem (0x58200#64) = s.getMem (0x58200#64) :=
  f _ (Or.inr (Or.inl ⟨by decide, by decide⟩))

#print axioms CallerFrame.log
end Alias29.U2752.HT3.Launch
