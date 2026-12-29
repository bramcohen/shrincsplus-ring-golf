import HT3Frames2752

/-! Statement and proofs; built by the lead before landing.

The installed list address at frame 258 of the heap layout is below its limit: after truncation to 32
bits and extension to 64 bits again there is room in the list. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem room258 :
    (((lists 258).truncate 32).zeroExtend 64).ult
      (((Alias29.U2752.HT3.Frames.limit 258 (lists 258)).truncate 32).zeroExtend 64) = true := by
  decide +kernel

#print axioms room258
end Alias29.U2752.HT3.Frames
