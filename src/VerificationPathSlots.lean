import Std
namespace Alias29.U2752.PathSlots
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 5000
def count (a b : Fin 2) (g : Fin 5) :=
 [4+a.val+b.val, 8, 9-a.val, 8, 7-b.val].getD g.val 0
def first (a b : Fin 2) (g : Fin 5) :=
 [0, 4+a.val+b.val, 12+a.val+b.val, 21+b.val, 29+b.val].getD g.val 0
abbrev Slot (a b : Fin 2) := (g : Fin 5) × Fin (count a b g)
theorem fits_group : ∀ (a b : Fin 2) (g : Fin 5),
 first a b g + count a b g ≤ 36 := by decide +kernel
variable {a b : Fin 2}
def address (s : Slot a b) : Fin 36 :=
 ⟨first a b s.1 + s.2.val,
   Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.2.isLt _) (fits_group _ _ _)⟩
end Alias29.U2752.PathSlots
