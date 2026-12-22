import Uniform2754ChainLateProofDpPackedDigits
import Uniform2754WorkerProfileCoef

namespace Uniform2754.ProfileFit.Packed
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

def poly (p : Profile) : ℕ → ℕ
  | 0 => 1
  | i+1 => poly p i * (1 + rateN p i * radix)

def fact : ℕ → ℕ
  | 0 => 1
  | d+1 => (d+1)*fact d

theorem unit_digit (d : ℕ) : digit 1 (d+1) = 0 := by
  rw [tail_digit, Nat.div_eq_of_lt (by decide : 1 < radix)]
  simp [digit]

theorem expand (p : Profile) (i : ℕ) (hi : i < 28)
    (prev : ∀ d, digit (poly p i) d ≤ 9^i) (d : ℕ) :
    digit (poly p (i+1)) d =
      digit (poly p i) d + rateN p i * digit (poly p i * radix) d ∧
    digit (poly p (i+1)) d ≤ 9^(i+1) := by
  have step (j : ℕ) :
      digit (poly p i) j + rateN p i * digit (poly p i * radix) j ≤ 9^(i+1) := by
    have b : rateN p i ≤ 8 := by unfold rateN; split_ifs <;> decide
    have c : digit (poly p i * radix) j ≤ 9^i := by
      cases j with
      | zero => rw [first]; exact Nat.zero_le _
      | succ j => rw [shifted]; exact prev j
    exact (Nat.add_le_add (prev j) (Nat.mul_le_mul b c)).trans_eq (by ring)
  have small (j : ℕ) := (step j).trans_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 9) hi).trans_lt (by decide : 9^28 < radix))
  rw [poly, show poly p i * (1 + rateN p i * radix) =
    poly p i + rateN p i * (poly p i * radix) by ring, lin _ _ _ small]
  exact ⟨rfl, step d⟩

theorem bounded (p : Profile) (i : ℕ) (hi : i ≤ 28) (d : ℕ) :
    digit (poly p i) d ≤ 9^i := by
  induction i generalizing d with
  | zero =>
    cases d with
    | zero => rw [poly]; decide
    | succ d => rw [poly, unit_digit]; exact Nat.zero_le _
  | succ i ih => exact (expand p i hi (ih (by omega)) d).2

theorem spec (p : Profile) (i : ℕ) (hi : i ≤ 28) (d : ℕ) :
    ((digit (poly p i) d * fact d : ℕ) : ℚ) = p.coeff i d * 2048^d := by
  induction i generalizing d with
  | zero =>
    cases d with
    | zero => rw [poly, head_digit, Nat.mod_eq_of_lt (by decide : 1 < radix)]; simp [fact, Profile.coeff]
    | succ d => simp [poly, unit_digit, Profile.coeff]
  | succ i ih =>
    have le : i ≤ 28 := by omega
    rw [(expand p i hi (bounded p i le) d).1]
    cases d with
    | zero =>
      rw [first, mul_zero, add_zero, ih le]
      simp [Profile.coeff, coeff_zero_right]
    | succ d =>
      rw [shifted, add_mul, show rateN p i * digit (poly p i) d * fact (d+1) =
        (d+1) * rateN p i * (digit (poly p i) d * fact d) by rw [fact]; ring,
        Nat.cast_add, Nat.cast_mul ((d+1)*rateN p i), ih le, ih le, Profile.coeff, rate_eq]
      push_cast
      ring

#print axioms spec
end Uniform2754.ProfileFit.Packed
