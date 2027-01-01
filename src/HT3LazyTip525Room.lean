import HT3Frames2752

/-! Statement and proofs; built by the lead before landing.

The list address of the tip at frame 525 is below the limit of the list: the address
after truncation to 32 bits and extension to 64 bits again has room. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem room525 :
    (0x4bcd98 : Word).ult
      (((Alias29.U2752.HT3.Frames.limit 525 (lists 525)).truncate 32).zeroExtend 64) = true := by
  decide +kernel

#print axioms room525
end Alias29.U2752.HT3.Frames
