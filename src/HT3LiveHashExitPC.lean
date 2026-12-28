import HT3LaunchRight2752

/-! Statement and proofs; built by the lead before landing.

The address of the right-tip entry plus 308 is the address of the seek step plus 0x238, in both modes. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem rightPC_twins (m : Mode) : rightPC m + 308 = HT3.Launch.seek m + 0x238 := by
  cases m <;> rfl

#print axioms rightPC_twins
end Alias29.U2752.HT3.Launch
