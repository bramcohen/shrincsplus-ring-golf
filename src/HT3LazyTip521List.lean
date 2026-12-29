import HT3Frames2752

/-! Statement and proofs; built by the lead before landing.

The installed list address at frame 521 of the heap layout, truncated to 32 bits and extended to 64
again, is the address 0x4bc7f8 of the list of the previous frame. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem list521 : ((lists 521).truncate 32).zeroExtend 64 = 0x4bc7f8 := by
  decide +kernel

#print axioms list521
end Alias29.U2752.HT3.Frames
