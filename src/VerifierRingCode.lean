import VerifierPosition2752
import Alias29FieldPhysical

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
abbrev first.res : Result := eval% ((symRun { noAlias := true } (block 0 51) (addr 0) 51).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem first : (symRun { noAlias := true } (block 0 51) (addr 0) 51) = some first.res := Eq.refl (some first.res)
#print axioms first
abbrev second.res : Result := eval% ((symRun { noAlias := true } (block 52 15) (addr 52) 15).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem second : (symRun { noAlias := true } (block 52 15) (addr 52) 15) = some second.res := Eq.refl (some second.res)
#print axioms second
abbrev guard.res : Result := eval% ((symRun { noAlias := true } (block 68 16) (addr 68) 16).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem guard : (symRun { noAlias := true } (block 68 16) (addr 68) 16) = some guard.res := Eq.refl (some guard.res)
#print axioms guard
abbrev wide.res : Result := eval% ((symRun { noAlias := true } (block 85 38) (addr 85) 38).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wide : (symRun { noAlias := true } (block 85 38) (addr 85) 38) = some wide.res := Eq.refl (some wide.res)
#print axioms wide
abbrev mid1.res : Result := eval% ((symRun { noAlias := true } (block 124 19) (addr 124) 19).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem mid1 : (symRun { noAlias := true } (block 124 19) (addr 124) 19) = some mid1.res := Eq.refl (some mid1.res)
#print axioms mid1
abbrev mid2.res : Result := eval% ((symRun { noAlias := true } (block 144 19) (addr 144) 19).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem mid2 : (symRun { noAlias := true } (block 144 19) (addr 144) 19) = some mid2.res := Eq.refl (some mid2.res)
#print axioms mid2
abbrev mid3.res : Result := eval% ((symRun { noAlias := true } (block 164 19) (addr 164) 19).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem mid3 : (symRun { noAlias := true } (block 164 19) (addr 164) 19) = some mid3.res := Eq.refl (some mid3.res)
#print axioms mid3
abbrev mid4.res : Result := eval% ((symRun { noAlias := true } (block 184 19) (addr 184) 19).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem mid4 : (symRun { noAlias := true } (block 184 19) (addr 184) 19) = some mid4.res := Eq.refl (some mid4.res)
#print axioms mid4
abbrev mid5.res : Result := eval% ((symRun { noAlias := true } (block 204 15) (addr 204) 15).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem mid5 : (symRun { noAlias := true } (block 204 15) (addr 204) 15) = some mid5.res := Eq.refl (some mid5.res)
#print axioms mid5
abbrev last0.res : Result := eval% ((symRun { noAlias := true } (block 220 18) (addr 220) 18).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem last0 : (symRun { noAlias := true } (block 220 18) (addr 220) 18) = some last0.res := Eq.refl (some last0.res)
#print axioms last0
abbrev last1.res : Result := eval% ((symRun { noAlias := true } (block 239 15) (addr 239) 15).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem last1 : (symRun { noAlias := true } (block 239 15) (addr 239) 15) = some last1.res := Eq.refl (some last1.res)
#print axioms last1
abbrev last2.res : Result := eval% ((symRun { noAlias := true } (block 255 15) (addr 255) 15).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem last2 : (symRun { noAlias := true } (block 255 15) (addr 255) 15) = some last2.res := Eq.refl (some last2.res)
#print axioms last2
abbrev finish.res : Result := eval% ((symRun { noAlias := true } (block 271 11) (addr 271) 11).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem finish : (symRun { noAlias := true } (block 271 11) (addr 271) 11) = some finish.res := Eq.refl (some finish.res)
#print axioms finish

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
