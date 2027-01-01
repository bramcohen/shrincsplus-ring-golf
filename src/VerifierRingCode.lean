import VerifierPosition2752
import Alias29FieldPhysical

set_option debug.skipKernelTC false

/-! Cut the 2,752-byte verifier's `ringDigits` at its twelve indexed LHU
instructions. Straight-line execution computes the read addresses and checks
all the preceding byte stores. The last block falls through to `unpack`. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

def addr (i : ℕ) := 4728#64 + BitVec.ofNat 64 (4*i)
def block (i len : ℕ) := (ringDigits.drop i).take len
abbrev Here := CodeAt image 4728#64 ringDigits

theorem length : ringDigits.length = 282 := by
  have h := lengths
  simp only [List.map_cons, List.cons.injEq] at h
  exact h.2.2.1

theorem part (code : Here) (i len : ℕ) (h : i + len ≤ 282) :
    CodeAt image (addr i) (block i len) := CodeAt.sub code i len (by rw [length]; exact h)

-- Each block ends just before an LHU, except for the final writes.
shrincs_block first := symRun { noAlias := true } (block 0 51) (addr 0) 51
shrincs_block second := symRun { noAlias := true } (block 52 15) (addr 52) 15
shrincs_block guard := symRun { noAlias := true } (block 68 16) (addr 68) 16
shrincs_block wide := symRun { noAlias := true } (block 85 38) (addr 85) 38
shrincs_block mid1 := symRun { noAlias := true } (block 124 19) (addr 124) 19
shrincs_block mid2 := symRun { noAlias := true } (block 144 19) (addr 144) 19
shrincs_block mid3 := symRun { noAlias := true } (block 164 19) (addr 164) 19
shrincs_block mid4 := symRun { noAlias := true } (block 184 19) (addr 184) 19
shrincs_block mid5 := symRun { noAlias := true } (block 204 15) (addr 204) 15
shrincs_block last0 := symRun { noAlias := true } (block 220 18) (addr 220) 18
shrincs_block last1 := symRun { noAlias := true } (block 239 15) (addr 239) 15
shrincs_block last2 := symRun { noAlias := true } (block 255 15) (addr 255) 15
shrincs_block finish := symRun { noAlias := true } (block 271 11) (addr 271) 11

#print axioms length
#print axioms part
#print axioms first
#print axioms second
#print axioms guard
#print axioms wide
#print axioms mid1
#print axioms mid2
#print axioms mid3
#print axioms mid4
#print axioms mid5
#print axioms last0
#print axioms last1
#print axioms last2
#print axioms finish
end Alias29.U2752.Verifier.RingDigits
