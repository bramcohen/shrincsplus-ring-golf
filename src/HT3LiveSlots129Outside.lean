import HT3LaunchGroupRecords2752
import HT3LaunchGroup1292752

/-! Statement and proofs; built by the lead before landing.

Every record slot of frame 129 lies outside the record at 0x4bbcd0. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem slots129_outside :
    ∀ d ∈ [slots129.first, slots129.second, slots129.third, slots129.fourth,
      slots129.left, slots129.right, slots129.parent], outsideRecord 0x4bbcd0 d := by
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (unfold outsideRecord slots129; decide +kernel)

#print axioms slots129_outside
end Alias29.U2752.HT3.Launch.Group
