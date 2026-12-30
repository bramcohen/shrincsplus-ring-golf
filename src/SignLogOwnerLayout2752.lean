import SignLogOwnerJumpCode2752

/-! The four opening windows are checked separately. Each equality
is restricted to the words used by the path. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem shared_div : CodeAt image 0x151c (window 0x151c 18) :=
  CodeAt.of_take (by decide) (by decide) (by rw [helper.len]; decide)
    (by rw [helper.len]; decide +kernel)

private theorem shared_four : CodeAt image 0x71a4 (window 0x71a4 40) :=
  CodeAt.of_take (by decide) (by decide) (by rw [four.len]; decide)
    (by rw [four.len]; decide +kernel)

private theorem shared_five : CodeAt image 0x725c (window 0x725c 40) :=
  CodeAt.of_take (by decide) (by decide) (by rw [five.len]; decide)
    (by rw [five.len]; decide +kernel)

private theorem shared_six : CodeAt image 0x7314 (window 0x7314 102) :=
  CodeAt.of_take (by decide) (by decide) (by rw [six.len]; decide)
    (by rw [six.len]; decide +kernel)

theorem log_layout : Layout image :=
  ⟨branch_code,⟨shared_div,shared_four,shared_five,shared_six⟩,Pack.strip_here⟩

#print axioms shared_div
#print axioms shared_four
#print axioms shared_five
#print axioms shared_six
#print axioms log_layout
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
