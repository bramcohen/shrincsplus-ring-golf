import HT3LazyJoin65List
import HT3LazyJoin130List

/-! Statement and proofs; built by the lead before landing.

The installed list destination 0x3238b0 of frame 65 is at most the installed list destination
0x3c7ef0 of frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem join65_left_bound : (0x3238b0 : Word).toNat ≤ (0x3c7ef0 : Word).toNat := by
  decide

#print axioms join65_left_bound
end Alias29.U2752.HT3.Launch.Group
