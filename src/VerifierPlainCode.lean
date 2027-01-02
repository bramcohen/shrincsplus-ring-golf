import SymIrAbbrev2752
import VerifierLayerCode

/-! One loop trip in the actual plain-chain group. The end of
ChainDigit falls through to two stores and the mask update. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LayerDraw (part partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

abbrev init.res : Result :=
  ⟨⟨{ RegFile.init with r1 := (eR .x23), r9 := (bA (eR .x4) (eC 192)), r24 := (eC 0), r25 := (eC 0) }, [], []⟩, (eC 0x22e8), .fuel, 4, 4⟩
theorem init : (symRun {} (part 186 4) 8920 4) = some init.res := by rfl
abbrev load.res : Result :=
  let e0 := (bA (eR .x4) (eC 80))
  let e1 := (.ld e0)
  let e2 := (bL (eR .x25) (eC 5))
  let e3 := (bA e1 e2)
  let e4 := (bA (eR .x4) (eC 56))
  let e5 := (.ld e4)
  let e6 := (bL (eR .x25) (eC 3))
  let e7 := (bA e6 (eC 0x4000))
  let e8 := (.ld e7)
  ⟨⟨{ RegFile.init with r10 := (.ld e3), r11 := (.ld (bA e3 (eC 8))), r12 := (.ld (bA e3 (eC 16))), r13 := (bO (bO (bL (eR .x1) (eC 12)) (bL (eR .x26) (eC 16))) (bL (eR .x25) (eC 28))), r14 := (eR .x27), r15 := (bS (bS (.ld (bA (eR .x4) (eC 48))) (.bin .sltu (eR .x25) e5)) e8), r16 := e8, r17 := e6, r18 := e7, r30 := e5 }, [], [.valid ⟨(some e6), 0x4000#64⟩ 8, .valid (mA .x4 48) 8, .valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8, .valid (mA .x4 80) 8, .valid (mA .x4 56) 8]⟩, (eC 0x233c), .fuel, 21, 21⟩
theorem load : (symRun {} (part 190 21) 8936 21) = some load.res := by rfl
abbrev save.res : Result :=
  let e0 := (bL (eR .x25) (eC 4))
  let e1 := (bL (eR .x12) (eR .x25))
  let e2 := (bA (eR .x25) (eC 1))
  ⟨⟨{ RegFile.init with r5 := (bA e0 (eC 0x1000)), r6 := e1, r24 := (bO (eR .x24) e1), r25 := e2 }, [(⟨(some e0), 0x1618#64⟩, (eR .x11)), (⟨(some e0), 0x1610#64⟩, (eR .x10))], [.valid ⟨(some e0), 0x1618#64⟩ 8, .valid ⟨(some e0), 0x1610#64⟩ 8]⟩, (.ite .ltu e2 (eR .x3) (eC 0x22e8) (eC 0x23fc)), .branch, 9, 9⟩
theorem save : (symRun {} (part 250 9) 9176 9) = some save.res := by rfl

theorem chainAt : CodeAt image 9020 (ChainDigit.code.take 39) := partAt 211 39 (by decide)

#print axioms init
#print axioms load
#print axioms save
#print axioms chainAt
end Alias29.U2752.Verifier.Plain
