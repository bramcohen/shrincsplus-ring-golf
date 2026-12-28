import HT3LaunchGroupFour2752

/-! Statement and proofs; built by the lead before landing.

The installed list address 0x3ca650 of frame 131 is at most the installed list address 0x490a40 of the
frame-262 join. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem join131_left_bound : (0x3ca650 : Word).toNat ≤ (0x490a40 : Word).toNat := by
  decide

#print axioms join131_left_bound
end Alias29.U2752.HT3.Launch.Group
