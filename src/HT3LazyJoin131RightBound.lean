import HT3LaunchGroupFour2752

/-! Statement and proofs; built by the lead before landing.

The installed list address 0x3ca650 of frame 131 is at most the installed list address 0x490de8 of the
frame-263 join. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem join131_right_bound : (0x3ca650 : Word).toNat ≤ (0x490de8 : Word).toNat := by
  decide

#print axioms join131_right_bound
end Alias29.U2752.HT3.Launch.Group
