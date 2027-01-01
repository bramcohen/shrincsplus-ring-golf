import HT3Frames2752

/-! Statement and proofs; built by the lead before landing.

The list address of the tip at frame 527 is below the limit of the list: the address
after truncation to 32 bits and extension to 64 bits again has room. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem room527 :
    (0x4bd068 : Word).ult
      (((Alias29.U2752.HT3.Frames.limit 527 (lists 527)).truncate 32).zeroExtend 64) = true := by
  decide +kernel

#print axioms room527
end Alias29.U2752.HT3.Frames
