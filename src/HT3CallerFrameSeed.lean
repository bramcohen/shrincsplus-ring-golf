import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

The caller frame of the HT3 launch keeps the seed words 16 and 24. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem CallerFrame.seed {s t : MachineState} (f : CallerFrame s t) (x : Word)
    (hx : x = 16 ∨ x = 24) : t.getMem x = s.getMem x :=
  f x (Or.inl (by rcases hx with rfl | rfl <;> decide))

#print axioms CallerFrame.seed
end Alias29.U2752.HT3.Launch
