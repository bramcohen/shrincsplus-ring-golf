import VerifierImage2752

set_option debug.skipKernelTC false

/-! The four occurrences of the 57-word sibling reader. Share one
symbolic execution of each basic block across all four placements. -/
namespace Alias29.U2752.Verifier.Sibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def part (i n : ℕ) := (sibling.drop i).take n

shrincs_block dispatch := symRun {} (part 0 7) 4096 7
shrincs_block divide := symRun {} (part 7 16) 4096 16
shrincs_block residue := symRun {} (part 23 11) 4096 11
shrincs_block multiply := symRun {} (part 34 7) 4096 7
shrincs_block test := symRun {} (part 41 2) 4096 2
shrincs_block deny := symRun {} (part 43 2) 4096 2
shrincs_block insert := symRun {} (part 46 3) 4096 3
shrincs_block masked := symRun {} (part 49 8) 4096 8

/-- The repeated edge and final handoff in owner and layers. -/
def Site (pc : Word) : Prop :=
  pc = 7464 ∨ pc = 7896 ∨ pc = 11264 ∨ pc = 11704

theorem Site.code {pc : Word} (h : Site pc) : CodeAt image pc sibling := by
  rcases h with rfl | rfl | rfl | rfl
  all_goals exact CodeAt.of_take (by decide) (by decide) (by decide +kernel) rfl

#print axioms dispatch
#print axioms divide
#print axioms residue
#print axioms multiply
#print axioms test
#print axioms deny
#print axioms insert
#print axioms masked
#print axioms Site.code
end Alias29.U2752.Verifier.Sibling
