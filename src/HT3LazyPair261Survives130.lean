import HT3LaunchGroupFour2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The three reads pending at frame 130 survive the pair writes of frame 261. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem pair261_survives130 :
    survives (pairWrites 261) 130 0x4902f0 0x490698 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> unfold pairWrites <;> decide +kernel

#print axioms pair261_survives130
end Alias29.U2752.HT3.Launch.Group
