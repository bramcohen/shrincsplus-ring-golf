import VerifierImage2752

set_option debug.skipKernelTC false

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

shrincs_block loadToken := symRun {} (part 0 17) 12000#64 17
shrincs_block restoreDigit := symRun {} (part 17 19) 12068#64 19
shrincs_block expand := symRun {} (part 36 7) 12144#64 7
shrincs_block check := symRun {} (part 43 7) 12172#64 7
shrincs_block deny := symRun {} (part 50 3) 12200#64 3
shrincs_block order := symRun {} (part 53 7) 12212#64 7
shrincs_block otherFirst := symRun {} (part 60 5) 12240#64 5
shrincs_block currentFirst := symRun {} (part 65 4) 12260#64 4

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
