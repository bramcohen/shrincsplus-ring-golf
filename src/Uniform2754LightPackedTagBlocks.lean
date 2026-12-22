import Uniform2754LightCachedTable
import Uniform2754LightTagFast

/-! UNTESTED. One block covers the sixteen pairs of trailing labels
for a fixed side, occupancy class and leading label. Absent stages
require no block proofs. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightLiveFit

variable (q : Nat) (i : Fin 3) (d : Nat → JointStrip) (pc : Nat → Nat × Nat)

def tagBlock (m a : Nat) :=
  (List.range 16).all fun j =>
    testTag q i d (packedFast pc) m (16*a+j)

theorem testTag_of_blocks (m : Nat)
    (blocks : 0 < (pc m).1 → ∀ a < 24, tagBlock q i d pc m a = true) :
    ∀ n < 384, testTag q i d (packedFast pc) m n = true := by
  intro n hn
  by_cases w : (pc m).1 = 0
  · simp [testTag, savedTag, packedFast, w]
  have h := blocks (Nat.pos_of_ne_zero w) (n/16) (by omega)
  simp only [tagBlock, List.all_eq_true, List.mem_range] at h
  have hit := h (n%16) (by omega)
  rw [show 16*(n/16)+n%16 = n by omega] at hit
  exact hit

#print axioms testTag_of_blocks
end Uniform2754.LightNumericBill
