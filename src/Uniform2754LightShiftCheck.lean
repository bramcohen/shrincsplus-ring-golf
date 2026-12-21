import Uniform2754LightMaskedCheck
/-!
UNTESTED (not built by the author).

The kernel check of the pilot compares `(dot >>> (lane * 80)) &&& vals` with the limit.  `shift_digit` reads a field of a
shifted number as a field of the original (`Z >>> a`, stride `b`, index `i`, kept width `g ≤ b`), and `shifted_check` is
`masked_le` for a shifted left side: the low `g` bits of the lane at bit offset `s + w * i` of `Z` are at most `b i`.
No `sorry`.
-/
namespace Uniform2754.LightShiftCheck
open Alias29.Radix Uniform2754.LightMaskedCheck

theorem shift_digit (Z a b i g : Nat) (hg : g ≤ b) :
    (Z >>> a) / (2 ^ b) ^ i % 2 ^ b % 2 ^ g = Z / 2 ^ (a + b * i) % 2 ^ g := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hg)]

theorem shifted_check (w g c Z s r ones guard vals : Nat) (b : Nat → Nat) (hg : g + 1 ≤ w)
    (hones : ones = rep w c) (hguard : guard = ones <<< g) (hvals : vals = ones * mask g)
    (hb : ∀ i, i < c → b i < 2 ^ g) (hr : r = encode (2 ^ w) c b)
    (h : Nat.beq (((r ||| guard) - ((Z >>> s) &&& vals)) &&& guard) guard = true) :
    ∀ i, i < c → Z / 2 ^ (s + w * i) % 2 ^ g ≤ b i := by
  intro i hi
  have := masked_le w g c (Z >>> s) r ones guard vals b hg hones hguard hvals hb hr h i hi
  rwa [shift_digit Z s w i g (by omega)] at this

#print axioms shift_digit
#print axioms shifted_check
end Uniform2754.LightShiftCheck
