import VerifierImage2752

/-! The actual 69 words of the final HT3 edge in the 2,752-byte verifier.
Split at the two multiply-adds, the bounds check and the two orders. -/
namespace Alias29.U2752.Verifier.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def part (off len : ℕ) := (top.drop off).take len

private theorem here : CodeAt image 12000 top := by
  have sizes := lengths
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at sizes
  rcases sizes with ⟨a,b,c,d,e,f,g,h,_⟩
  apply CodeAt.of_append
    (pre := entry ++ position ++ ringDigits ++ unpack ++ ring ++ owner ++ layers)
    (post := compareKey)
  · rfl
  · simp only [List.length_append, a,b,c,d,e,f,g]
    rfl
  · simp only [List.length_append, a,b,c,d,e,f,g,h]
    decide

theorem partAt (off len : ℕ) (bound : off + len ≤ 69) :
    CodeAt image (12000#64 + BitVec.ofNat 64 (4*off)) (part off len) :=
  CodeAt.sub here off len (by rw [show top.length = 69 by decide +kernel]; exact bound)

abbrev loadToken.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x3140#64))
  let e1 : E := (.bin .mul e0 (.c 0x127cb#64))
  let e2 : E := (.ld (.c 0x1120#64))
  let e3 : E := (.bin .add e1 e2)
  let e4 : E := (.bin .sltu e3 e1)
  let e5 : E := (.ld (.c 0x3148#64))
  let e6 : E := (.bin .mul e5 (.c 0x127cb#64))
  let e7 : E := (.bin .mulhu e0 (.c 0x127cb#64))
  let e8 : E := (.bin .add e6 e7)
  let e9 : E := (.bin .add e8 e4)
  ⟨⟨{ RegFile.init with r5 := e4, r6 := e3, r7 := e9, r8 := e8, r9 := (.c 0x127cb#64), r18 := e3, r19 := e9 }, [], []⟩, (.c 0x2f24#64), .fuel, 17, 26⟩
theorem loadToken : (symRun {} (part 0 17) 12000#64 17) = some loadToken.res := by rfl
abbrev restoreDigit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 32#64))
  let e1 : E := (.bin .remu e0 (.c 5#64))
  let e2 : E := (.ld (.c 40#64))
  let e3 : E := (.bin .remu e2 (.c 5#64))
  let e4 : E := (.bin .add e1 e3)
  let e5 : E := (.bin .add e4 (.c 5#64))
  let e6 : E := (.bin .srl (.reg .x20) (.c 19#64))
  let e7 : E := (.bin .remu (.reg .x21) (.c 5#64))
  let e8 : E := (.bin .sll e7 (.c 1#64))
  let e9 : E := (.bin .add e6 e8)
  let e10 : E := (.bin .remu e9 (.c 5#64))
  let e11 : E := (.bin .sub e5 e10)
  let e12 : E := (.bin .remu e11 (.c 5#64))
  let e13 : E := (.bin .sll e12 (.c 19#64))
  ⟨⟨{ RegFile.init with r6 := (.bin .srl e13 (.c 19#64)), r7 := (.reg .x18), r8 := (.reg .x19), r9 := (.c 5#64), r10 := e13, r11 := e10, r12 := e8, r17 := (.c 5#64) }, [], []⟩, (.c 0x2f70#64), .fuel, 19, 34⟩
theorem restoreDigit : (symRun {} (part 17 19) 12068#64 19) = some restoreDigit.res := by rfl
abbrev expand.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.reg .x7) (.reg .x9))
  let e1 : E := (.bin .add e0 (.reg .x6))
  let e2 : E := (.bin .sltu e1 e0)
  let e3 : E := (.bin .mul (.reg .x8) (.reg .x9))
  let e4 : E := (.bin .mulhu (.reg .x7) (.reg .x9))
  let e5 : E := (.bin .add e3 e4)
  ⟨⟨{ RegFile.init with r5 := e2, r6 := e1, r7 := (.bin .add e5 e2), r8 := e5 }, [], []⟩, (.c 0x2f8c#64), .fuel, 7, 16⟩
theorem expand : (symRun {} (part 36 7) 12144#64 7) = some expand.res := by rfl
abbrev check.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x7) (.c 19#64))
  let e1 : E := (.bin .srl (.reg .x6) (.c 45#64))
  let e2 : E := (.bin .or e0 e1)
  let e3 : E := (.bin .srl e2 (.c 56#64))
  ⟨⟨{ RegFile.init with r5 := e3, r6 := (.bin .sll (.reg .x6) (.c 19#64)), r7 := e2, r8 := (.c 131#64) }, [], []⟩, (.ite .ltu e3 (.c 131#64) (.c 0x2fb4#64) (.c 0x2fa8#64)), .branch, 7, 7⟩
theorem check : (symRun {} (part 43 7) 12172#64 7) = some check.res := by rfl
abbrev deny.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 1#64) }, [], []⟩, (.c 0x2fb0#64), .ecall, 2, 2⟩
theorem deny : (symRun {} (part 50 3) 12200#64 3) = some deny.res := by rfl
abbrev order.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .and (.reg .x22) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := (.bin .or (.reg .x6) (.bin .srl (.bin .sll (.reg .x20) (.c 45#64)) (.c 45#64))), r14 := (.c 0#64), r17 := (.c 0#64) }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0x2fe4#64) (.c 0x2fd0#64)), .branch, 7, 7⟩
theorem order : (symRun {} (part 53 7) 12212#64 7) = some order.res := by rfl
abbrev otherFirst.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.reg .x6), r13 := (.reg .x7), r15 := (.reg .x20), r16 := (.reg .x21) }, [], []⟩, (.c 0x2ff4#64), .jump, 5, 5⟩
theorem otherFirst : (symRun {} (part 60 5) 12240#64 5) = some otherFirst.res := by rfl
abbrev currentFirst.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.reg .x20), r13 := (.reg .x21), r15 := (.reg .x6), r16 := (.reg .x7) }, [], []⟩, (.c 0x2ff4#64), .fuel, 4, 4⟩
theorem currentFirst : (symRun {} (part 65 4) 12260#64 4) = some currentFirst.res := by rfl

#print axioms partAt
#print axioms loadToken
#print axioms restoreDigit
#print axioms expand
#print axioms check
#print axioms deny
#print axioms order
#print axioms otherFirst
#print axioms currentFirst
end Alias29.U2752.Verifier.Last
