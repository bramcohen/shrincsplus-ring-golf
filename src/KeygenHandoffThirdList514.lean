import HT3Frames2752

/-! Statement and proofs; built by the lead before landing.

The list word of frame 514, truncated to 32 bits and extended, is 0x4bbe20. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000

theorem lists514_word : ((lists 514).truncate 32).zeroExtend 64 = 0x4bbe20 := by
  decide +kernel

#print axioms lists514_word
end Alias29.U2752.HT3.Frames
