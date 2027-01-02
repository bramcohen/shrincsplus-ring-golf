import Uniform2752InteriorBandSieveExtraGroup

/-! Merge partial menus of the same full deletion key across prefixes. -/
namespace Uniform2752FrontBuckets
open Uniform2752InteriorBandSieveExtraGroup Uniform2752InteriorBandSieveUpperRef
set_option autoImplicit false

abbrev TermKey := Nat × Nat × Int

def menuBits (code : TermKey → Nat) : List TermKey → Nat
  | [] => 0
  | x :: xs => 2^(code x) ||| menuBits code xs

def unpack (decode : Nat → TermKey) (n mask : Nat) : List TermKey :=
  ((List.range n).filter fun j => mask.testBit j).map decode

theorem menuBits_bit (code : TermKey → Nat) (xs : List TermKey) (j : Nat) :
    (menuBits code xs).testBit j = true ↔ ∃ x ∈ xs, code x = j := by
  induction xs with
  | nil => simp [menuBits]
  | cons x xs ih =>
    simp only [menuBits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨y, hy, eq⟩)
      · exact ⟨x, Or.inl rfl, by first | exact h | exact h.symm⟩
      · exact ⟨y, Or.inr hy, eq⟩
    · rintro ⟨y, rfl | hy, eq⟩
      · left
        first | exact eq | exact eq.symm
      · exact Or.inr ⟨y, hy, eq⟩

theorem menuBits_append (code : TermKey → Nat) (xs ys : List TermKey) :
    menuBits code (xs ++ ys) = menuBits code xs ||| menuBits code ys := by
  induction xs with
  | nil => simp [menuBits]
  | cons x xs ih => simp only [List.cons_append, menuBits, ih, Nat.or_assoc]

theorem unpack_mem (code : TermKey → Nat) (decode : Nat → TermKey)
    (n : Nat) (xs : List TermKey)
    (ok : ∀ x ∈ xs, code x < n ∧ decode (code x) = x) (x : TermKey) :
    x ∈ unpack decode n (menuBits code xs) ↔ x ∈ xs := by
  simp only [unpack, List.mem_map, List.mem_filter, List.mem_range, menuBits_bit]
  constructor
  · rintro ⟨j, ⟨_, y, hy, rfl⟩, rfl⟩
    rw [(ok y hy).2]
    exact hy
  · intro hx
    exact ⟨code x, ⟨(ok x hx).1, x, hx, rfl⟩, (ok x hx).2⟩

theorem merged_max (code : TermKey → Nat) (decode : Nat → TermKey)
    (n : Nat) (xs ys : List TermKey)
    (ok : ∀ x ∈ xs ++ ys, code x < n ∧ decode (code x) = x)
    (q r i l : Nat) :
    (mxOf q r i (unpack decode n (menuBits code xs ||| menuBits code ys))).getD l 0 =
      (mxOf q r i (xs ++ ys)).getD l 0 := by
  rw [← menuBits_append]
  exact mxOf_congr q r i _ _ (unpack_mem code decode n _ ok) l

#print axioms menuBits_bit
#print axioms menuBits_append
#print axioms unpack_mem
#print axioms merged_max

end Uniform2752FrontBuckets
