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

abbrev dispatch.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x24) (.c 24#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add e1 (.c 0xffffffffffffffff#64))
  let e3 : E := (.bin .and e2 e1)
  ⟨⟨{ RegFile.init with r5 := e2, r6 := e3, r7 := (.ld (.reg .x24)), r8 := (.ld (.bin .add (.reg .x24) (.c 8#64))), r9 := e1, r24 := (.bin .add (.reg .x24) (.c 32#64)) }, [], [.valid ⟨(some (.reg .x24)), 8#64⟩ 8, .valid ⟨(some (.reg .x24)), 0#64⟩ 8, .valid ⟨(some (.reg .x24)), 24#64⟩ 8]⟩, (.ite .eq e3 (.c 0#64) (.c 0x10c4#64) (.c 0x101c#64)), .branch, 7, 7⟩
theorem dispatch : (symRun {} (part 0 7) 4096 7) = some dispatch.res := by rfl
abbrev divide.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x8) (.c 131#64))
  let e1 : E := (.bin .sll e0 (.c 32#64))
  let e2 : E := (.bin .srl (.reg .x7) (.c 32#64))
  let e3 : E := (.bin .or e1 e2)
  let e4 : E := (.bin .remu e3 (.c 131#64))
  let e5 : E := (.bin .sll e4 (.c 32#64))
  let e6 : E := (.bin .sll (.reg .x7) (.c 32#64))
  let e7 : E := (.bin .srl e6 (.c 32#64))
  let e8 : E := (.bin .or e5 e7)
  let e9 : E := (.bin .divu e3 (.c 131#64))
  let e10 : E := (.bin .sll e9 (.c 32#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .or (.bin .divu e8 (.c 131#64)) e10), r8 := (.bin .divu (.reg .x8) (.c 131#64)), r10 := (.bin .remu e8 (.c 131#64)), r11 := (.c 131#64), r12 := e10 }, [], []⟩, (.c 0x1040#64), .fuel, 16, 34⟩
theorem divide : (symRun {} (part 7 16) 4096 16) = some divide.res := by rfl
abbrev residue.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x20) (.reg .x9))
  let e1 : E := (.bin .remu (.c 0x100000000#64) (.reg .x9))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := (.bin .remu (.bin .add (.bin .mul (.bin .remu (.bin .srl (.bin .sll (.reg .x21) (.c 8#64)) (.c 8#64)) (.reg .x9)) (.bin .mul e1 e1)) e0) (.reg .x9)) }, [], []⟩, (.c 0x102c#64), .fuel, 11, 29⟩
theorem residue : (symRun {} (part 23 11) 4096 11) = some residue.res := by rfl
abbrev multiply.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x7) (.reg .x9))
  let e1 : E := (.bin .add e0 (.reg .x6))
  let e2 : E := (.bin .sltu e1 e0)
  let e3 : E := (.bin .mul (.reg .x8) (.reg .x9))
  let e4 : E := (.bin .mulhu (.reg .x7) (.reg .x9))
  let e5 : E := (.bin .add e3 e4)
  ⟨⟨{ RegFile.init with r5 := e2, r6 := e1, r7 := (.bin .add e5 e2), r8 := e5 }, [], []⟩, (.c 0x101c#64), .fuel, 7, 16⟩
theorem multiply : (symRun {} (part 34 7) 4096 7) = some multiply.res := by rfl
abbrev test.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x7) (.c 56#64))
  ⟨⟨{ RegFile.init with r5 := e0 }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0x1014#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem test : (symRun {} (part 41 2) 4096 2) = some test.res := by rfl
abbrev deny.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 1#64) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem deny : (symRun {} (part 43 2) 4096 2) = some deny.res := by rfl
abbrev insert.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x10) (.c 56#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .or (.reg .x7) e0), r10 := e0 }, [], []⟩, (.c 0x102c#64), .jump, 3, 3⟩
theorem insert : (symRun {} (part 46 3) 4096 3) = some insert.res := by rfl
abbrev masked.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x7) (.reg .x9))
  let e1 : E := (.bin .and (.reg .x20) (.reg .x5))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .sltu e2 e0)
  let e4 : E := (.bin .mul (.reg .x8) (.reg .x9))
  let e5 : E := (.bin .mulhu (.reg .x7) (.reg .x9))
  let e6 : E := (.bin .add e4 e5)
  ⟨⟨{ RegFile.init with r5 := e3, r6 := e2, r7 := (.bin .add e6 e3), r8 := e6 }, [], []⟩, (.c 0x1020#64), .fuel, 8, 17⟩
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
