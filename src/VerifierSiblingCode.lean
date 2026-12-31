import VerifierImage2752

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

abbrev dispatch.res : Result := eval% ((symRun {} (part 0 7) 4096 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem dispatch : (symRun {} (part 0 7) 4096 7) = some dispatch.res := Eq.refl (some dispatch.res)
#print axioms dispatch
abbrev divide.res : Result := eval% ((symRun {} (part 7 16) 4096 16).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem divide : (symRun {} (part 7 16) 4096 16) = some divide.res := Eq.refl (some divide.res)
#print axioms divide
abbrev residue.res : Result := eval% ((symRun {} (part 23 11) 4096 11).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem residue : (symRun {} (part 23 11) 4096 11) = some residue.res := Eq.refl (some residue.res)
#print axioms residue
abbrev multiply.res : Result := eval% ((symRun {} (part 34 7) 4096 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem multiply : (symRun {} (part 34 7) 4096 7) = some multiply.res := Eq.refl (some multiply.res)
#print axioms multiply
abbrev test.res : Result := eval% ((symRun {} (part 41 2) 4096 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem test : (symRun {} (part 41 2) 4096 2) = some test.res := Eq.refl (some test.res)
#print axioms test
abbrev deny.res : Result := eval% ((symRun {} (part 43 2) 4096 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem deny : (symRun {} (part 43 2) 4096 2) = some deny.res := Eq.refl (some deny.res)
#print axioms deny
abbrev insert.res : Result := eval% ((symRun {} (part 46 3) 4096 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem insert : (symRun {} (part 46 3) 4096 3) = some insert.res := Eq.refl (some insert.res)
#print axioms insert
abbrev masked.res : Result := eval% ((symRun {} (part 49 8) 4096 8).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem masked : (symRun {} (part 49 8) 4096 8) = some masked.res := Eq.refl (some masked.res)
#print axioms masked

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
