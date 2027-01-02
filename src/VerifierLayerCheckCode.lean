import SymIrAbbrev2752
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

abbrev load.res : Result :=
  let e0 := (bL (eR .x23) (eC 5))
  let e1 := (bA (eR .x4) (eC 32))
  let e2 := (.ld e1)
  ⟨⟨{ RegFile.init with r5 := (bA e0 (eC 0x3000)), r6 := (.bin .remu (eR .x29) e2), r7 := (.ld (bA e0 (eC 0x3160))), r8 := (.ld (bA e0 (eC 0x3168))), r9 := e2 }, [], [.valid ⟨(some e0), 0x3168#64⟩ 8, .valid ⟨(some e0), 0x3160#64⟩ 8, .valid (mA .x4 32) 8]⟩, (eC 0x2224), .fuel, 7, 10⟩
theorem load : (symRun {} (part 134 7) 8712 7) = some load.res := by rfl
abbrev restore.res : Result :=
  let e0 := (bM (eR .x7) (eR .x9))
  let e1 := (bA e0 (eR .x6))
  let e2 := (.bin .sltu e1 e0)
  let e3 := (bM (eR .x8) (eR .x9))
  let e4 := (.bin .mulhu (eR .x7) (eR .x9))
  let e5 := (bA e3 e4)
  ⟨⟨{ RegFile.init with r5 := e2, r6 := e1, r7 := (bA e5 e2), r8 := e5 }, [], []⟩, (eC 0x2240), .fuel, 7, 16⟩
theorem restore : (symRun {} (part 141 7) 8740 7) = some restore.res := by rfl
abbrev test.res : Result :=
  let e0 := (bA (eR .x4) (eC 96))
  let e1 := (.ld e0)
  let e2 := (bR (eR .x7) e1)
  ⟨⟨{ RegFile.init with r8 := e2, r9 := (eC 131) }, [], [.valid (mA .x4 96) 8]⟩, (.ite .ltu e2 (eC 131) (eC 0x225c) (eC 0x2250)), .branch, 4, 4⟩
theorem test : (symRun {} (part 148 4) 8768 4) = some test.res := by rfl
abbrev stopHigh.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 1), r10 := (eC 1) }, [], []⟩, (eC 0x2258), .ecall, 2, 2⟩
theorem stopHigh : (symRun {} (part 152 3) 8784 3) = some stopHigh.res := by rfl
abbrev save.res : Result :=
  let e0 := (bA (eR .x4) (eC 40))
  let e1 := (.ld e0)
  ⟨⟨{ RegFile.init with r3 := e1, r5 := (eC 0x4000), r10 := (bA (eR .x4) (eC 104)), r11 := (bA (bL e1 (eC 3)) (eC 0x4000)) }, [(⟨none, 0x1148#64⟩, (eR .x7)), (⟨none, 0x1140#64⟩, (eR .x6))], [.ne (mA .x4 40) ⟨none, 0x1140#64⟩, .ne (mA .x4 40) ⟨none, 0x1148#64⟩, .valid (mA .x4 40) 8]⟩, (eC 0x227c), .fuel, 8, 8⟩
theorem save : (symRun { noAlias := true } (part 155 8) 8796 8) = some save.res := by rfl
abbrev testCover.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x12) (.c 0#64) (.c 0x22d8#64) (.c 0x22cc#64)), .branch, 1, 1⟩
theorem testCover : (symRun {} (part 182 1) 8904 1) = some testCover.res := by rfl
abbrev stopCover.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 1), r10 := (eC 1) }, [], []⟩, (eC 0x22d4), .ecall, 2, 2⟩
theorem stopCover : (symRun {} (part 183 3) 8908 3) = some stopCover.res := by rfl

theorem inlineAt : CodeAt image 8828 (VerifyCoverage.code.take 19) := partAt 163 19 (by decide)

#print axioms load
#print axioms restore
#print axioms save
#print axioms inlineAt
end Alias29.U2752.Verifier.LayerCheck
