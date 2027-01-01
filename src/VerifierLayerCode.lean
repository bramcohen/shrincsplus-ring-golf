import VerifierImage2752

set_option debug.skipKernelTC false

/-! Locate the verifier's shared draw routine and the HT0 setup.
All four layers execute the same instructions after PC 8188. -/
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem here : CodeAt image 8176 layers := by
  have sizes := lengths
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at sizes
  rcases sizes with ⟨a,b,c,d,e,f,g,_⟩
  apply CodeAt.of_append
    (pre := entry ++ position ++ ringDigits ++ unpack ++ ring ++ owner)
    (post := top ++ compareKey)
  · simp only [image, code, List.append_assoc]
  · simp only [List.length_append, a,b,c,d,e,f]
    rfl
  · simp only [List.length_append, a,b,c,d,e,f,g]
    decide

def part (off len : Nat) := (layers.drop off).take len

theorem partAt (off len : Nat) (bound : off + len ≤ 956) :
    CodeAt image (8176#64 + BitVec.ofNat 64 (4*off)) (part off len) :=
  CodeAt.sub here off len (by rw [show layers.length = 956 by decide +kernel]; exact bound)

shrincs_block init := symRun {} (part 0 3) 8176 3
shrincs_block request := symRun { noAlias := true } (part 3 24) 8188 24
shrincs_block loadRow := symRun {} (part 27 3) 8284 3
shrincs_block threshold := symRun {} (part 56 2) 8400 2
shrincs_block fail := symRun {} (part 58 3) 8408 3

theorem arithmetic : CodeAt image 8296 DrawArithmetic.code :=
  partAt 30 26 (by decide)

#print axioms partAt
#print axioms request
#print axioms arithmetic
end Alias29.U2752.Verifier.LayerDraw
