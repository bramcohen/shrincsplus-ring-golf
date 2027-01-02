import SymIrAbbrev2752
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

abbrev loadToken.res : Result :=
  let e0 := (.ld (eC 0x3140))
  let e1 := (bM e0 (eC 0x127cb))
  let e2 := (.ld (eC 0x1120))
  let e3 := (bA e1 e2)
  let e4 := (.bin .sltu e3 e1)
  let e5 := (.ld (eC 0x3148))
  let e6 := (bM e5 (eC 0x127cb))
  let e7 := (.bin .mulhu e0 (eC 0x127cb))
  let e8 := (bA e6 e7)
  let e9 := (bA e8 e4)
  ⟨⟨{ RegFile.init with r5 := e4, r6 := e3, r7 := e9, r8 := e8, r9 := (eC 0x127cb), r18 := e3, r19 := e9 }, [], []⟩, (eC 0x2f24), .fuel, 17, 26⟩
theorem loadToken : (symRun {} (part 0 17) 12000#64 17) = some loadToken.res := by rfl
abbrev restoreDigit.res : Result :=
  let e0 := (.ld (eC 32))
  let e1 := (.bin .remu e0 (eC 5))
  let e2 := (.ld (eC 40))
  let e3 := (.bin .remu e2 (eC 5))
  let e4 := (bA e1 e3)
  let e5 := (bA e4 (eC 5))
  let e6 := (bR (eR .x20) (eC 19))
  let e7 := (.bin .remu (eR .x21) (eC 5))
  let e8 := (bL e7 (eC 1))
  let e9 := (bA e6 e8)
  let e10 := (.bin .remu e9 (eC 5))
  let e11 := (bS e5 e10)
  let e12 := (.bin .remu e11 (eC 5))
  let e13 := (bL e12 (eC 19))
  ⟨⟨{ RegFile.init with r6 := (bR e13 (eC 19)), r7 := (eR .x18), r8 := (eR .x19), r9 := (eC 5), r10 := e13, r11 := e10, r12 := e8, r17 := (eC 5) }, [], []⟩, (eC 0x2f70), .fuel, 19, 34⟩
theorem restoreDigit : (symRun {} (part 17 19) 12068#64 19) = some restoreDigit.res := by rfl
abbrev expand.res : Result :=
  let e0 := (bM (eR .x7) (eR .x9))
  let e1 := (bA e0 (eR .x6))
  let e2 := (.bin .sltu e1 e0)
  let e3 := (bM (eR .x8) (eR .x9))
  let e4 := (.bin .mulhu (eR .x7) (eR .x9))
  let e5 := (bA e3 e4)
  ⟨⟨{ RegFile.init with r5 := e2, r6 := e1, r7 := (bA e5 e2), r8 := e5 }, [], []⟩, (eC 0x2f8c), .fuel, 7, 16⟩
theorem expand : (symRun {} (part 36 7) 12144#64 7) = some expand.res := by rfl
abbrev check.res : Result :=
  let e0 := (bL (eR .x7) (eC 19))
  let e1 := (bR (eR .x6) (eC 45))
  let e2 := (bO e0 e1)
  let e3 := (bR e2 (eC 56))
  ⟨⟨{ RegFile.init with r5 := e3, r6 := (bL (eR .x6) (eC 19)), r7 := e2, r8 := (eC 131) }, [], []⟩, (.ite .ltu e3 (eC 131) (eC 0x2fb4) (eC 0x2fa8)), .branch, 7, 7⟩
theorem check : (symRun {} (part 43 7) 12172#64 7) = some check.res := by rfl
abbrev deny.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 1), r10 := (eC 1) }, [], []⟩, (eC 0x2fb0), .ecall, 2, 2⟩
theorem deny : (symRun {} (part 50 3) 12200#64 3) = some deny.res := by rfl
abbrev order.res : Result :=
  let e0 := (bN (eR .x22) (eC 1))
  ⟨⟨{ RegFile.init with r5 := e0, r6 := (bO (eR .x6) (bR (bL (eR .x20) (eC 45)) (eC 45))), r14 := (eC 0), r17 := (eC 0) }, [], []⟩, (.ite .eq e0 (eC 0) (eC 0x2fe4) (eC 0x2fd0)), .branch, 7, 7⟩
theorem order : (symRun {} (part 53 7) 12212#64 7) = some order.res := by rfl
abbrev otherFirst.res : Result :=
  ⟨⟨{ RegFile.init with r12 := (eR .x6), r13 := (eR .x7), r15 := (eR .x20), r16 := (eR .x21) }, [], []⟩, (eC 0x2ff4), .jump, 5, 5⟩
theorem otherFirst : (symRun {} (part 60 5) 12240#64 5) = some otherFirst.res := by rfl
abbrev currentFirst.res : Result :=
  ⟨⟨{ RegFile.init with r12 := (eR .x20), r13 := (eR .x21), r15 := (eR .x6), r16 := (eR .x7) }, [], []⟩, (eC 0x2ff4), .fuel, 4, 4⟩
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
