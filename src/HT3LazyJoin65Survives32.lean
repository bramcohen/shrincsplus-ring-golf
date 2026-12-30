import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The three reads pending at frame 32 survive the parent writes of frame 65. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem join65_survives32 :
    survives (parentWrites 65) 32 0x321030 0x3238b0 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> unfold parentWrites <;> decide +kernel

#print axioms join65_survives32
end Alias29.U2752.HT3.Launch.Group
