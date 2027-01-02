import VerifierLayerCode
import CoverageRun

/-! Check the reconstructed sibling, save it for the first parent
and test coverage. The verifier replaces the coverage routine's RET
with a branch to the plain chains. -/
namespace Alias29.U2752.Verifier.LayerCheck
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LayerDraw (part partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

abbrev load.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x23) (.c 5#64))
  let e1 : E := (.bin .add (.reg .x4) (.c 32#64))
  let e2 : E := (.ld e1)
  ⟨⟨{ RegFile.init with r5 := (.bin .add e0 (.c 0x3000#64)), r6 := (.bin .remu (.reg .x29) e2), r7 := (.ld (.bin .add e0 (.c 0x3160#64))), r8 := (.ld (.bin .add e0 (.c 0x3168#64))), r9 := e2 }, [], [.valid ⟨(some e0), 0x3168#64⟩ 8, .valid ⟨(some e0), 0x3160#64⟩ 8, .valid ⟨(some (.reg .x4)), 32#64⟩ 8]⟩, (.c 0x2224#64), .fuel, 7, 10⟩
theorem load : (symRun {} (part 134 7) 8712 7) = some load.res := by rfl
abbrev restore.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x7) (.reg .x9))
  let e1 : E := (.bin .add e0 (.reg .x6))
  let e2 : E := (.bin .sltu e1 e0)
  let e3 : E := (.bin .mul (.reg .x8) (.reg .x9))
  let e4 : E := (.bin .mulhu (.reg .x7) (.reg .x9))
  let e5 : E := (.bin .add e3 e4)
  ⟨⟨{ RegFile.init with r5 := e2, r6 := e1, r7 := (.bin .add e5 e2), r8 := e5 }, [], []⟩, (.c 0x2240#64), .fuel, 7, 16⟩
theorem restore : (symRun {} (part 141 7) 8740 7) = some restore.res := by rfl
abbrev test.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 96#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .srl (.reg .x7) e1)
  ⟨⟨{ RegFile.init with r8 := e2, r9 := (.c 131#64) }, [], [.valid ⟨(some (.reg .x4)), 96#64⟩ 8]⟩, (.ite .ltu e2 (.c 131#64) (.c 0x225c#64) (.c 0x2250#64)), .branch, 4, 4⟩
theorem test : (symRun {} (part 148 4) 8768 4) = some test.res := by rfl
abbrev stopHigh.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 1#64) }, [], []⟩, (.c 0x2258#64), .ecall, 2, 2⟩
theorem stopHigh : (symRun {} (part 152 3) 8784 3) = some stopHigh.res := by rfl
abbrev save.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 40#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r3 := e1, r5 := (.c 0x4000#64), r10 := (.bin .add (.reg .x4) (.c 104#64)), r11 := (.bin .add (.bin .sll e1 (.c 3#64)) (.c 0x4000#64)) }, [(⟨none, 0x1148#64⟩, (.reg .x7)), (⟨none, 0x1140#64⟩, (.reg .x6))], [.ne ⟨(some (.reg .x4)), 40#64⟩ ⟨none, 0x1140#64⟩, .ne ⟨(some (.reg .x4)), 40#64⟩ ⟨none, 0x1148#64⟩, .valid ⟨(some (.reg .x4)), 40#64⟩ 8]⟩, (.c 0x227c#64), .fuel, 8, 8⟩
theorem save : (symRun { noAlias := true } (part 155 8) 8796 8) = some save.res := by rfl
abbrev testCover.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x12) (.c 0#64) (.c 0x22d8#64) (.c 0x22cc#64)), .branch, 1, 1⟩
theorem testCover : (symRun {} (part 182 1) 8904 1) = some testCover.res := by rfl
abbrev stopCover.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 1#64) }, [], []⟩, (.c 0x22d4#64), .ecall, 2, 2⟩
theorem stopCover : (symRun {} (part 183 3) 8908 3) = some stopCover.res := by rfl

theorem inlineAt : CodeAt image 8828 (VerifyCoverage.code.take 19) := partAt 163 19 (by decide)

#print axioms load
#print axioms restore
#print axioms save
#print axioms inlineAt
end Alias29.U2752.Verifier.LayerCheck
