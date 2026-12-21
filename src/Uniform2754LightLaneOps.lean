import Uniform2754LightMaskedCheck
/-!
UNTESTED (not built by the author).

Lane operations on packed vectors, for the `kernel` and `start` steps of the q16 pilot:

* `encode_lin`: a scalar combination `∑ d < s, c d * encode R l (a d)` is the packing of the combined lanes;
* `encode_mod`: reducing a packing modulo `R^t` keeps the first `t` lanes (`t ≤ l`, lanes below `R`);
* `crop_and`: the pilot's `X &&& mask (w*t)` form of the same reduction for `R = 2^w`;
* `encode_split`: a packing is its first `t` lanes plus `R^t` times the packing of the shifted rest.

No `sorry`.
-/
namespace Uniform2754.LightLaneOps
open Finset Alias29.Radix Uniform2754.LightMaskedCheck

theorem encode_lin (R l s : Nat) (c : Nat → Nat) (a : Nat → Nat → Nat) :
    ∑ d ∈ range s, c d * encode R l (a d) = encode R l (fun j => ∑ d ∈ range s, c d * a d j) := by
  unfold encode
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem encode_split (R t u : Nat) (a : Nat → Nat) :
    encode R (t + u) a = encode R t a + R ^ t * encode R u (fun j => a (t + j)) := by
  unfold encode
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

theorem encode_mod (R t u : Nat) (a : Nat → Nat) (ha : ∀ j, j < t → a j < R) :
    encode R (t + u) a % R ^ t = encode R t a := by
  rw [encode_split, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (encode_lt R t a ha)

theorem crop_and (w t u : Nat) (a : Nat → Nat) (ha : ∀ j, j < t → a j < 2 ^ w) :
    encode (2 ^ w) (t + u) a &&& mask (w * t) = encode (2 ^ w) t a := by
  have h : mask (w * t) = 2 ^ (w * t) - 1 := by simp [mask, Nat.shiftLeft_eq]
  rw [h, Nat.and_two_pow_sub_one_eq_mod, pow_mul]
  exact encode_mod (2 ^ w) t u a ha

#print axioms encode_lin
#print axioms encode_split
#print axioms encode_mod
#print axioms crop_and
end Uniform2754.LightLaneOps
