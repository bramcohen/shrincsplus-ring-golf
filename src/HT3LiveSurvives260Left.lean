import HT3LaunchGroupSide2752

/-! Statement and proofs; built by the lead before landing.

The single write at the frame 260 slot word leaves the frame 32 list words below the destination 0x4bc7f8. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem survives260 : survives [Frames.addr 260 + 24] 32 0x321030 0x4bc7f8 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> decide +kernel

#print axioms survives260
end Alias29.U2752.HT3.Launch.Group
