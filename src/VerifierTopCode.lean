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

abbrev loadToken.res : Result := eval% ((symRun {} (part 0 17) 12000#64 17).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem loadToken : (symRun {} (part 0 17) 12000#64 17) = some loadToken.res := Eq.refl (some loadToken.res)
#print axioms loadToken
abbrev restoreDigit.res : Result := eval% ((symRun {} (part 17 19) 12068#64 19).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem restoreDigit : (symRun {} (part 17 19) 12068#64 19) = some restoreDigit.res := Eq.refl (some restoreDigit.res)
#print axioms restoreDigit
abbrev expand.res : Result := eval% ((symRun {} (part 36 7) 12144#64 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem expand : (symRun {} (part 36 7) 12144#64 7) = some expand.res := Eq.refl (some expand.res)
#print axioms expand
abbrev check.res : Result := eval% ((symRun {} (part 43 7) 12172#64 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem check : (symRun {} (part 43 7) 12172#64 7) = some check.res := Eq.refl (some check.res)
#print axioms check
abbrev deny.res : Result := eval% ((symRun {} (part 50 3) 12200#64 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem deny : (symRun {} (part 50 3) 12200#64 3) = some deny.res := Eq.refl (some deny.res)
#print axioms deny
abbrev order.res : Result := eval% ((symRun {} (part 53 7) 12212#64 7).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem order : (symRun {} (part 53 7) 12212#64 7) = some order.res := Eq.refl (some order.res)
#print axioms order
abbrev otherFirst.res : Result := eval% ((symRun {} (part 60 5) 12240#64 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem otherFirst : (symRun {} (part 60 5) 12240#64 5) = some otherFirst.res := Eq.refl (some otherFirst.res)
#print axioms otherFirst
abbrev currentFirst.res : Result := eval% ((symRun {} (part 65 4) 12260#64 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem currentFirst : (symRun {} (part 65 4) 12260#64 4) = some currentFirst.res := Eq.refl (some currentFirst.res)
#print axioms currentFirst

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
