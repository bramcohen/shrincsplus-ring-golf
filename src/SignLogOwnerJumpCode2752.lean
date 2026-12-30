import SignLogOwnerZero2752
import SignLogOwnerFinish2752

/-! Local log-image instantiations of the generic dispatch, miss
and halt tests. See SignLogOwnerReturn2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.OwnerPath (Height resume byHeight)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2600000

theorem branch_code : Branches image := by
  constructor <;> intro l <;> cases l <;>
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem miss_code : MissBranches image := by
  intro l
  have code : CodeAt image (resume l + 16)
      [byHeight l 0x3490106f 0x2910106f 0x1d90106f] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  refine ⟨byHeight l 0x1b48 0x1a90 0x19d8,?_,by cases l <;> decide⟩
  intro s pc
  exact (CodeAt.fetch_at code 0 _ rfl s (by simpa using pc)).trans (by cases l <;> rfl)

theorem log_not_issued (s : MachineState) (pc : s.pc = 0x8ce8) : issued s = false := by
  have code : CodeAt image 0x8ce8 [0x81013383] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  rw [issued,CodeAt.fetch_at code 0 _ rfl s pc]
  rfl

theorem tail_code : TailCode image :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

#print axioms branch_code
#print axioms miss_code
#print axioms log_not_issued
#print axioms tail_code
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
