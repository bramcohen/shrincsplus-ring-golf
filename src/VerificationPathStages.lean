import VerificationPathSlots
import VerificationStages
namespace Alias29.U2752.PathSlots
open ShrincsGolf.Riscv VerifyStages
set_option autoImplicit false
def shallow (a b : Fin 2) (i : Fin 4) : Nat :=
 [0, a.val, 0, b.val].getD i.val 0
def extra (g : Fin 5) : Nat := [0, 1, 1, 1, 2].getD g.val 0
variable {a b : Fin 2} {g : Fin 5} {image : Image} {A B : Boundary}
structure Walk (image : Image) (a b : Fin 2) (g : Fin 5) (A B : Boundary) where
 inv : Nat → Boundary
 cost : Nat → Nat
 start : ∀ s, A s → inv (first a b g) s
 step : ∀ j : Fin (count a b g),
  let k := (address (a := a) (b := b) ⟨g, j⟩).val
  ∀ s, inv k s → Segment image (inv (k+1)) s 1 (cost k)
 finish : Stage image (inv (first a b g + count a b g)) B (extra g)
namespace Walk
variable (w : Walk image a b g A B)
end Walk
end Alias29.U2752.PathSlots
