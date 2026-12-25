import Uniform2754ImagesBlocks

/-! The 36 path entries of the public wire, in verifier order.
The slot permutation depends only on the two short-path flags. The
stream widths are a separate input so an image can use a different
split between low bits and carried digits. -/

namespace Alias29.U2752.PathSlots
open Alias29.U2754.Images.Format
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 5000

/-- Group 0 is the few-time path. Layer i uses group i.succ. -/
def count (a b : Fin 2) (g : Fin 5) :=
  [4+a.val+b.val, 8, 9-a.val, 8, 7-b.val].getD g.val 0

def first (a b : Fin 2) (g : Fin 5) :=
  [0, 4+a.val+b.val, 12+a.val+b.val, 21+b.val, 29+b.val].getD g.val 0

/-- The five lists of match-bit counts in the predecessor format. -/
def pieces (a b : Fin 2) : List (List Nat) :=
  [8 :: ([7,9,9,4,4].take (3+a.val+b.val)).reverse,
   0 :: [6,8,9,7,6,5,5].reverse,
   0 :: ([6,8,9,7,6,5,4,4].take (8-a.val)).reverse,
   0 :: [6,9,9,7,6,5,5].reverse,
   0 :: ([8,7,6,4,4,4].take (6-b.val)).reverse]

theorem wire_groups : ∀ a b : Fin 2,
    (pieces a b).flatten = path a.val b.val ∧
    ∀ g : Fin 5, ((pieces a b).getD g.val []).length = count a b g ∧
      ((pieces a b).take g.val).flatten.length = first a b g := by decide +kernel

abbrev Slot (a b : Fin 2) := (g : Fin 5) × Fin (count a b g)

theorem fits_group : ∀ (a b : Fin 2) (g : Fin 5),
    first a b g + count a b g ≤ 36 := by decide +kernel

variable {a b : Fin 2}

def address (s : Slot a b) : Fin 36 :=
  ⟨first a b s.1 + s.2.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.2.isLt _) (fits_group _ _ _)⟩

def group (a b : Fin 2) (k : Fin 36) : Fin 5 :=
  if k.val < 4+a.val+b.val then 0
  else if k.val < 12+a.val+b.val then 1
  else if k.val < 21+b.val then 2
  else if k.val < 29+b.val then 3
  else 4

theorem contains : ∀ (a b : Fin 2) (k : Fin 36),
    let g := group a b k
    first a b g ≤ k.val ∧ k.val < first a b g + count a b g := by decide +kernel

def locate (a b : Fin 2) (k : Fin 36) : Slot a b :=
  ⟨group a b k, k.val - first a b (group a b k),
    by have h := contains a b k; dsimp only at h; omega⟩

theorem address_locate (a b : Fin 2) (k : Fin 36) : address (locate a b k) = k :=
  Fin.ext (Nat.add_sub_of_le (contains a b k).1)

theorem locate_address (s : Slot a b) : locate a b (address s) = s := by
  have h : ∀ (x y : Fin 2) (g : Fin 5) (j : Fin (count x y g)),
      locate x y (address (a := x) (b := y) ⟨g,j⟩) = ⟨g,j⟩ := by decide +kernel
  exact h a b s.1 s.2

/-- Both directions work for arbitrary payloads, including the 36 high digits. -/
def regroup (a b : Fin 2) (X : Type) : Codec (Fin 36 → X) (Slot a b → X) where
  put f s := f (address s)
  get f k := f (locate a b k)
  read f := funext fun k => congrArg f (address_locate a b k)
  write f := funext fun s => congrArg f (locate_address s)

#print axioms wire_groups
#print axioms locate_address
#print axioms regroup
end Alias29.U2752.PathSlots
