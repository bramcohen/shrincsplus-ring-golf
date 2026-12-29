import HT3LaunchGroup1292752

/-! Statement and proofs; built by the lead before landing.

The writes of the group at frame 129 leave the frame 64 list words and the parent slot of the 129 slots below the destination 0x3c3030 untouched. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem slots129_parent_survives : survives (groupWrites 129) 64 slots129.parent 0x3c3030 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> decide +kernel

#print axioms slots129_parent_survives
end Alias29.U2752.HT3.Launch.Group
