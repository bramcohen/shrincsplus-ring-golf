import RetainColumnBands2752

namespace RetainPacked2752.Products
open RetainBatch2752
set_option autoImplicit false

def side (c i : Nat) (x : Column) :=
  interval c c x && decide (min x.1.x 3 = i)

def fourParts (u b q c : Nat) (xs : Batch Column) :=
  radix stateIndex 27
    (slice u b q (side c 0) xs ++ slice u b q (side c 1) xs ++
     slice u b q (side c 2) xs ++ slice u b q (side c 3) xs)

theorem value_parts (F : Column → Nat) (c : Nat) (xs : Batch Column) :
    value F (xs.filter fun x => interval c c x.1) =
      value F (xs.filter fun x => side c 0 x.1) +
      (value F (xs.filter fun x => side c 1 x.1) +
      (value F (xs.filter fun x => side c 2 x.1) +
       value F (xs.filter fun x => side c 3 x.1))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,w⟩
    have disj : min a.1.x 3 = 0 ∨ min a.1.x 3 = 1 ∨
        min a.1.x 3 = 2 ∨ min a.1.x 3 = 3 := by omega
    cases gate : interval c c a <;> rcases disj with h|h|h|h <;>
      simp only [List.filter_cons, side, gate, h] at ih ⊢ <;>
      simp [value] at ih ⊢ <;> omega

end RetainPacked2752.Products
