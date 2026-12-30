import HT3Frames2752

/-! Statement and proofs; built by the lead before landing.

The list address of frame 128, truncated to 32 bits and extended again, is 0x3c3030. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem list128 : ((lists 128).truncate 32).zeroExtend 64 = 0x3c3030 := by
  decide +kernel

#print axioms list128
end Alias29.U2752.HT3.Frames
