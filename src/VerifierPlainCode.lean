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

abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.reg .x23), r9 := (.bin .add (.reg .x4) (.c 192#64)), r24 := (.c 0#64), r25 := (.c 0#64) }, [], []⟩, (.c 0x22e8#64), .fuel, 4, 4⟩
theorem init : (symRun {} (part 186 4) 8920 4) = some init.res := by rfl
abbrev load.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 80#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll (.reg .x25) (.c 5#64))
  let e3 : E := (.bin .add e1 e2)
  let e4 : E := (.bin .add (.reg .x4) (.c 56#64))
  let e5 : E := (.ld e4)
  let e6 : E := (.bin .sll (.reg .x25) (.c 3#64))
  let e7 : E := (.bin .add e6 (.c 0x4000#64))
  let e8 : E := (.ld e7)
  ⟨⟨{ RegFile.init with r10 := (.ld e3), r11 := (.ld (.bin .add e3 (.c 8#64))), r12 := (.ld (.bin .add e3 (.c 16#64))), r13 := (.bin .or (.bin .or (.bin .sll (.reg .x1) (.c 12#64)) (.bin .sll (.reg .x26) (.c 16#64))) (.bin .sll (.reg .x25) (.c 28#64))), r14 := (.reg .x27), r15 := (.bin .sub (.bin .sub (.ld (.bin .add (.reg .x4) (.c 48#64))) (.bin .sltu (.reg .x25) e5)) e8), r16 := e8, r17 := e6, r18 := e7, r30 := e5 }, [], [.valid ⟨(some e6), 0x4000#64⟩ 8, .valid ⟨(some (.reg .x4)), 48#64⟩ 8, .valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8, .valid ⟨(some (.reg .x4)), 80#64⟩ 8, .valid ⟨(some (.reg .x4)), 56#64⟩ 8]⟩, (.c 0x233c#64), .fuel, 21, 21⟩
theorem load : (symRun {} (part 190 21) 8936 21) = some load.res := by rfl
abbrev save.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x25) (.c 4#64))
  let e1 : E := (.bin .sll (.reg .x12) (.reg .x25))
  let e2 : E := (.bin .add (.reg .x25) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := (.bin .add e0 (.c 0x1000#64)), r6 := e1, r24 := (.bin .or (.reg .x24) e1), r25 := e2 }, [(⟨(some e0), 0x1618#64⟩, (.reg .x11)), (⟨(some e0), 0x1610#64⟩, (.reg .x10))], [.valid ⟨(some e0), 0x1618#64⟩ 8, .valid ⟨(some e0), 0x1610#64⟩ 8]⟩, (.ite .ltu e2 (.reg .x3) (.c 0x22e8#64) (.c 0x23fc#64)), .branch, 9, 9⟩
theorem save : (symRun {} (part 250 9) 9176 9) = some save.res := by rfl

theorem chainAt : CodeAt image 9020 (ChainDigit.code.take 39) := partAt 211 39 (by decide)

#print axioms init
#print axioms load
#print axioms save
#print axioms chainAt
end Alias29.U2752.Verifier.Plain
