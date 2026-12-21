import Uniform2754LightLaneShift
/-!
UNTESTED (not built by the author).

The lane form of the pilot's `bump` rounding: after the right shift by `s` bits, masking every lane to its low `k` bits
(`k + s ≤ w`) leaves exactly the quotients `g i / 2^s`, provided each quotient is below `2^k`:
`(encode (2^w) (m+1) g / 2^s) &&& encode (2^w) (m+1) (fun _ => 2^k-1) = encode (2^w) (m+1) (fun i => g i / 2^s)`.
For the pilot `w = 352`, `s = 24`, `k = 300`, `g i = a i * c + (2^24-1)`, so the quotient is the upward rounded
`ceil (a i * c / 2^24)`.  No `sorry`.
-/
namespace Uniform2754.LightLaneRound
open Finset Alias29.Radix Uniform2754.LightMaskedCheck Uniform2754.LightLaneShift

theorem round_lanes (w s k m : Nat) (g : Nat → Nat) (hk : k + s ≤ w) (hz : g (m + 1) = 0)
    (hg : ∀ i, i < m + 1 → g i / 2 ^ s < 2 ^ k) (hlt : ∀ i, i < m + 1 → g i < 2 ^ w) :
    (encode (2 ^ w) (m + 1) g / 2 ^ s) &&& encode (2 ^ w) (m + 1) (fun _ => 2 ^ k - 1) =
      encode (2 ^ w) (m + 1) (fun i => g i / 2 ^ s) := by
  have hs : s ≤ w := by omega
  have hpos : 0 < 2 ^ s := Nat.pos_pow_of_pos s (by norm_num)
  have hkw : 2 ^ k ≤ 2 ^ (w - s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 2 ^ (w - s) * 2 ^ s = 2 ^ w := by rw [← pow_add]; congr 1; omega
  have hk1 : 2 ^ k - 1 < 2 ^ w := by
    have : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 0 < 2 ^ k := Nat.pos_pow_of_pos k (by norm_num)
    omega
  rw [shift_lanes w s m g hs hz]
  have hd : ∀ i, i < m + 1 → g i / 2 ^ s + 2 ^ (w - s) * (g (i + 1) % 2 ^ s) < 2 ^ w := by
    intro i hi
    have hq : g i / 2 ^ s < 2 ^ (w - s) := Nat.lt_of_lt_of_le (hg i hi) hkw
    have hr : g (i + 1) % 2 ^ s + 1 ≤ 2 ^ s := Nat.mod_lt _ hpos
    calc g i / 2 ^ s + 2 ^ (w - s) * (g (i + 1) % 2 ^ s)
        < 2 ^ (w - s) + 2 ^ (w - s) * (g (i + 1) % 2 ^ s) := Nat.add_lt_add_right hq _
      _ = 2 ^ (w - s) * (g (i + 1) % 2 ^ s + 1) := by ring
      _ ≤ 2 ^ (w - s) * 2 ^ s := Nat.mul_le_mul_left _ hr
      _ = 2 ^ w := hP
  rw [land_encode w (m + 1) _ _ hd (fun _ _ => hk1)]
  unfold encode
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have e1 := Nat.and_two_pow_sub_one_eq_mod (g i / 2 ^ s + 2 ^ (w - s) * (g (i + 1) % 2 ^ s)) k
  have e2 : 2 ^ (w - s) = 2 ^ k * 2 ^ (w - s - k) := by rw [← pow_add]; congr 1; omega
  have e3 : (g i / 2 ^ s + 2 ^ (w - s) * (g (i + 1) % 2 ^ s)) % 2 ^ k = g i / 2 ^ s := by
    rw [e2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (hg i hi')
  rw [e1, e3]

#print axioms round_lanes
end Uniform2754.LightLaneRound
