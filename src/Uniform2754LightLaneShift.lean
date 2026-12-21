import Uniform2754LightMaskedCheck
/-!
UNTESTED (not built by the author).

Shifting a packed vector right by `s` bits moves the low `s` bits of every lane into the top of the lane below.
`shift_lanes`: for `m+1` lanes of `w` bits with `s ≤ w` and no lane above,
`encode (2^w) (m+1) g / 2^s = encode (2^w) (m+1) d` where `d i = g i / 2^s + 2^(w-s) * (g (i+1) % 2^s)`.
This is the lane form of the pilot's rounding step `(high * c + spread * mask 24) >>> 24`.  No `sorry`.
-/
namespace Uniform2754.LightLaneShift
open Finset Alias29.Radix

theorem shift_lanes (w s m : Nat) (g : Nat → Nat) (hs : s ≤ w) (hz : g (m + 1) = 0) :
    encode (2 ^ w) (m + 1) g / 2 ^ s =
      encode (2 ^ w) (m + 1) (fun i => g i / 2 ^ s + 2 ^ (w - s) * (g (i + 1) % 2 ^ s)) := by
  have hpos : 0 < 2 ^ s := by positivity
  have hw : 2 ^ w = 2 ^ s * 2 ^ (w - s) := by rw [← pow_add]; congr 1; omega
  have e1 : ∀ i, g i = 2 ^ s * (g i / 2 ^ s) + g i % 2 ^ s := fun i => (Nat.div_add_mod _ _).symm
  have hlast : g (m + 1) % 2 ^ s = 0 := by rw [hz]; simp
  unfold encode
  set A := ∑ i ∈ range (m + 1), (g i / 2 ^ s) * (2 ^ w) ^ i with hA
  set B := ∑ i ∈ range m, (g (i + 1) % 2 ^ s) * (2 ^ w) ^ i with hB
  have l1 : ∑ i ∈ range (m + 1), g i * (2 ^ w) ^ i =
      2 ^ s * A + ∑ i ∈ range (m + 1), (g i % 2 ^ s) * (2 ^ w) ^ i := by
    rw [hA, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [e1 i]
    ring
  have l2 : ∑ i ∈ range (m + 1), (g i % 2 ^ s) * (2 ^ w) ^ i =
      g 0 % 2 ^ s + ∑ i ∈ range m, (g (i + 1) % 2 ^ s) * (2 ^ w) ^ (i + 1) := by
    rw [Finset.sum_range_succ']
    simp [Nat.add_comm]
  have l4 : ∑ i ∈ range m, (g (i + 1) % 2 ^ s) * (2 ^ w) ^ (i + 1) = 2 ^ s * (2 ^ (w - s) * B) := by
    rw [hB, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (2 ^ w) ^ (i + 1) = (2 ^ w) ^ i * (2 ^ s * 2 ^ (w - s)) := by
      rw [pow_succ]; exact congrArg ((2 ^ w) ^ i * ·) hw
    rw [hp]
    ring
  have l3 : ∑ i ∈ range (m + 1), (g i / 2 ^ s + 2 ^ (w - s) * (g (i + 1) % 2 ^ s)) * (2 ^ w) ^ i =
      A + 2 ^ (w - s) * B := by
    have : ∀ i ∈ range (m + 1), (g i / 2 ^ s + 2 ^ (w - s) * (g (i + 1) % 2 ^ s)) * (2 ^ w) ^ i =
        (g i / 2 ^ s) * (2 ^ w) ^ i + 2 ^ (w - s) * ((g (i + 1) % 2 ^ s) * (2 ^ w) ^ i) := by
      intro i _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_succ (fun i => (g (i + 1) % 2 ^ s) * (2 ^ w) ^ i) m, hlast]
    simp [hA, hB]
  rw [l3, l1, l2, l4]
  have : g 0 % 2 ^ s < 2 ^ s := Nat.mod_lt _ hpos
  have h5 : 2 ^ s * A + (g 0 % 2 ^ s + 2 ^ s * (2 ^ (w - s) * B)) =
      g 0 % 2 ^ s + 2 ^ s * (A + 2 ^ (w - s) * B) := by ring
  rw [h5, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt this, Nat.zero_add]

#print axioms shift_lanes
end Uniform2754.LightLaneShift
