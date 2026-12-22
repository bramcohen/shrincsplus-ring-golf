import Uniform2754LightPositiveBatch

/-! UNTESTED. Ten reduced arrival batches suffice at each positive remaining count.
Stage two uses the restricted labels. Stages three through five use all labels. -/
namespace Uniform2754.LightPositiveBatch

abbrev Tables := Nat → Fin 3 → Nat → Data

def restricted (a z : Nat) := min (tags z) (if a < 2 then 2 else 1)
def full (_ : Nat) (z : Nat) := tags z

def triple (X : Tables) (r : Nat) (i : Fin 3) :=
  let u := 16*2^i.val
  batch (4096*(u-1)) u r restricted (X r i 2) &&
    batch (8192*(u-1)) (2*u-1) r full (X r i 3) &&
    batch (131072*(u-1)) (32*u-31) r full (X r i 4)

def ten (X : Tables) (r : Nat) :=
  triple X r 0 && triple X r 1 && triple X r 2 &&
    batch 4096 1 r full (X r 0 5)

theorem ten_zero (X : Tables) : ten X 0 = true := by
  simp [ten, triple, batch, positiveAt, List.all_eq_true]

#print axioms ten_zero
end Uniform2754.LightPositiveBatch
