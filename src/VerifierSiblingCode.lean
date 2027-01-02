import SymIrAbbrev2752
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

abbrev dispatch.res : Result :=
  let e0 := (bA (eR .x24) (eC 24))
  let e1 := (.ld e0)
  let e2 := (bA e1 (eC 0xffffffffffffffff))
  let e3 := (bN e2 e1)
  ⟨⟨{ RegFile.init with r5 := e2, r6 := e3, r7 := (.ld (eR .x24)), r8 := (.ld (bA (eR .x24) (eC 8))), r9 := e1, r24 := (bA (eR .x24) (eC 32)) }, [], [.valid (mA .x24 8) 8, .valid (mA .x24 0) 8, .valid (mA .x24 24) 8]⟩, (.ite .eq e3 (eC 0) (eC 0x10c4) (eC 0x101c)), .branch, 7, 7⟩
theorem dispatch : (symRun {} (part 0 7) 4096 7) = some dispatch.res := by rfl
abbrev divide.res : Result :=
  let e0 := (.bin .remu (eR .x8) (eC 131))
  let e1 := (bL e0 (eC 32))
  let e2 := (bR (eR .x7) (eC 32))
  let e3 := (bO e1 e2)
  let e4 := (.bin .remu e3 (eC 131))
  let e5 := (bL e4 (eC 32))
  let e6 := (bL (eR .x7) (eC 32))
  let e7 := (bR e6 (eC 32))
  let e8 := (bO e5 e7)
  let e9 := (.bin .divu e3 (eC 131))
  let e10 := (bL e9 (eC 32))
  ⟨⟨{ RegFile.init with r7 := (bO (.bin .divu e8 (eC 131)) e10), r8 := (.bin .divu (eR .x8) (eC 131)), r10 := (.bin .remu e8 (eC 131)), r11 := (eC 131), r12 := e10 }, [], []⟩, (eC 0x1040), .fuel, 16, 34⟩
theorem divide : (symRun {} (part 7 16) 4096 16) = some divide.res := by rfl
abbrev residue.res : Result :=
  let e0 := (.bin .remu (eR .x20) (eR .x9))
  let e1 := (.bin .remu (eC 0x100000000) (eR .x9))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := (.bin .remu (bA (bM (.bin .remu (bR (bL (eR .x21) (eC 8)) (eC 8)) (eR .x9)) (bM e1 e1)) e0) (eR .x9)) }, [], []⟩, (eC 0x102c), .fuel, 11, 29⟩
theorem residue : (symRun {} (part 23 11) 4096 11) = some residue.res := by rfl
abbrev multiply.res : Result :=
  let e0 := (bM (eR .x7) (eR .x9))
  let e1 := (bA e0 (eR .x6))
  let e2 := (.bin .sltu e1 e0)
  let e3 := (bM (eR .x8) (eR .x9))
  let e4 := (.bin .mulhu (eR .x7) (eR .x9))
  let e5 := (bA e3 e4)
  ⟨⟨{ RegFile.init with r5 := e2, r6 := e1, r7 := (bA e5 e2), r8 := e5 }, [], []⟩, (eC 0x101c), .fuel, 7, 16⟩
theorem multiply : (symRun {} (part 34 7) 4096 7) = some multiply.res := by rfl
abbrev test.res : Result :=
  let e0 := (bR (eR .x7) (eC 56))
  ⟨⟨{ RegFile.init with r5 := e0 }, [], []⟩, (.ite .eq e0 (eC 0) (eC 0x1014) (eC 0x1008)), .branch, 2, 2⟩
theorem test : (symRun {} (part 41 2) 4096 2) = some test.res := by rfl
abbrev deny.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 1), r10 := (eC 1) }, [], []⟩, (eC 0x1008), .fuel, 2, 2⟩
theorem deny : (symRun {} (part 43 2) 4096 2) = some deny.res := by rfl
abbrev insert.res : Result :=
  let e0 := (bL (eR .x10) (eC 56))
  ⟨⟨{ RegFile.init with r7 := (bO (eR .x7) e0), r10 := e0 }, [], []⟩, (eC 0x102c), .jump, 3, 3⟩
theorem insert : (symRun {} (part 46 3) 4096 3) = some insert.res := by rfl
abbrev masked.res : Result :=
  let e0 := (bM (eR .x7) (eR .x9))
  let e1 := (bN (eR .x20) (eR .x5))
  let e2 := (bA e0 e1)
  let e3 := (.bin .sltu e2 e0)
  let e4 := (bM (eR .x8) (eR .x9))
  let e5 := (.bin .mulhu (eR .x7) (eR .x9))
  let e6 := (bA e4 e5)
  ⟨⟨{ RegFile.init with r5 := e3, r6 := e2, r7 := (bA e6 e3), r8 := e6 }, [], []⟩, (eC 0x1020), .fuel, 8, 17⟩
theorem masked : (symRun {} (part 49 8) 4096 8) = some masked.res := by rfl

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
