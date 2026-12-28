import HT3Frames2752
import JoinLabelWords

/-! Statement and proofs; built by the lead before landing.

The modulus word of frame 130 half, truncated to 32 bits and extended to 64 again, is the divisor of the
join label at divisor 16. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem join130_modulus :
    ((w (modulus (130 / 2))).truncate 32).zeroExtend 64 = Uniform2752.JoinLabel.divisor 16 := by
  decide +kernel

#print axioms join130_modulus
end Alias29.U2752.HT3.Frames
