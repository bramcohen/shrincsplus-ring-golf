import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

The modulus installed at frame 130, the parent of the right tip at frame 260, truncated to 32 bits and
extended to 64 bits again, is the divisor of one pair. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem right_modulus :
    ((Frames.w (Frames.modulus (260/2))).truncate 32).zeroExtend 64 = divisor 1 := by
  decide +kernel

#print axioms right_modulus
end Alias29.U2752.HT3.Launch.Group
