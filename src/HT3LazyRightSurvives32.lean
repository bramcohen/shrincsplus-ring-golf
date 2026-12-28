import HT3LaunchGroupJoin2752
import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

The three pending reads of the right tip at frame 260, the cursor of frame 260, the cursor of frame 130
and the list word at 0x4902f0 plus 24, survive the writes of frame 260. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem right_survives : survives (parentWrites 260) 32 0x321030 0x4902f0 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> unfold parentWrites <;> decide +kernel

#print axioms right_survives
end Alias29.U2752.HT3.Launch.Group
