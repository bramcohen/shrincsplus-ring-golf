import HT3Frames2752

/-! Statement and proofs; built by the lead before landing.

The list address 0x4bcac8 of frame 523 is below the limit of the installed list of frame 523. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem room523 :
    (0x4bcac8 : Word).ult
      (((Alias29.U2752.HT3.Frames.limit 523 (lists 523)).truncate 32).zeroExtend 64) = true := by
  decide +kernel

#print axioms room523
end Alias29.U2752.HT3.Frames
