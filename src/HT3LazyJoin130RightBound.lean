import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

The installed list destination 0x3c7ef0 of frame 130 is at most the installed list destination
0x490698 of frame 261. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem join130_right_bound : (0x3c7ef0 : Word).toNat ≤ (0x490698 : Word).toNat := by
  decide

#print axioms join130_right_bound
end Alias29.U2752.HT3.Launch.Group
