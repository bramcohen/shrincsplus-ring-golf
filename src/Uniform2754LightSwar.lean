import Alias29Radix
/-!
UNTESTED (not built by the author).

Fieldwise comparison of packed digit vectors by one subtraction (the SWAR trick, in arithmetic form).  For vectors
`a`, `b` of length `l` whose digits are below `H`, with base `R ≥ 2 * H`, the Nat
`encode R l b + encode R l (fun _ => H) - encode R l a` is the packed vector of `b i + H - a i`
(`swar_sub`): no borrow crosses a digit because `b i + H - a i ≥ 1` and `< 2 * H ≤ R`.  Its digit `i` is at least `H`
exactly when `a i ≤ b i` (`swar_le`), so one kernel subtraction and the guard test decide all `l` comparisons.  For
`R = 2^w` and `H = 2^(w-1)` the test `digit ≥ H` is the guard bit of the usual `(b ||| G) - a) &&& G`.
No `sorry`.
-/
namespace Uniform2754.LightSwar
open Finset Alias29.Radix

theorem encode_add (R l : Nat) (f g : Nat → Nat) :
    encode R l (fun i => f i + g i) = encode R l f + encode R l g := by
  unfold encode
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => add_mul _ _ _

theorem swar_sub (R H l : Nat) (a b : Nat → Nat) (ha : ∀ i, i < l → a i < H) :
    encode R l b + encode R l (fun _ => H) - encode R l a =
      encode R l (fun i => b i + H - a i) := by
  have h : encode R l (fun i => b i + H - a i) + encode R l a =
      encode R l b + encode R l (fun _ => H) := by
    rw [← encode_add, ← encode_add]
    unfold encode
    refine sum_congr rfl fun i hi => ?_
    have h1 := ha i (mem_range.mp hi)
    have h2 : b i + H - a i + a i = b i + H := by omega
    simp only [h2]
  omega

theorem swar_digit (R H l : Nat) (hR : 0 < R) (hH : 2 * H ≤ R) (a b : Nat → Nat)
    (ha : ∀ i, i < l → a i < H) (hb : ∀ i, i < l → b i < H) (i : Nat) (hi : i < l) :
    unpack R (encode R l b + encode R l (fun _ => H) - encode R l a) i = b i + H - a i := by
  rw [swar_sub R H l a b ha]
  exact extract R hR l _ (fun j hj => by
    have h1 := ha j hj
    have h2 := hb j hj
    omega) i hi

theorem swar_le (R H l : Nat) (hR : 0 < R) (hH : 2 * H ≤ R) (a b : Nat → Nat)
    (ha : ∀ i, i < l → a i < H) (hb : ∀ i, i < l → b i < H) (i : Nat) (hi : i < l) :
    H ≤ unpack R (encode R l b + encode R l (fun _ => H) - encode R l a) i ↔ a i ≤ b i := by
  rw [swar_digit R H l hR hH a b ha hb i hi]
  have h1 := ha i hi
  have h2 := hb i hi
  omega

#print axioms swar_sub
#print axioms swar_digit
#print axioms swar_le
end Uniform2754.LightSwar
