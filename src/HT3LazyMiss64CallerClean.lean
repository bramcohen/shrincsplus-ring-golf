import HT3LaunchLazyLoaded2752

/-! Statement and proofs; built by the lead before landing.

The limit word of frame 32, at the frame plus 8, is untouched by the parent stores of frame 128 and the refilled writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem miss64_caller_clean :
    untouched (addr 128 :: (addr 128 + 24) :: refilledWrites) (addr 32 + 8) := by
  unfold untouched refilledWrites
  decide +kernel

#print axioms miss64_caller_clean
end Alias29.U2752.HT3.Launch.Group
