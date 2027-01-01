import Uniform2754ChainLateProofDpPacked

namespace Uniform2754.ProfileFit.Packed.Heavy
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
set_option autoImplicit false

def limit (i : ℕ) := 3^(i+min i 4)

theorem grow (p : Profile) (hp : p.high+p.mid ≤ 4) (i : ℕ) :
    limit i + rateN p i * limit i ≤ limit (i+1) := by
  by_cases a : i < 4
  · have b : rateN p i ≤ 8 := by unfold rateN; split_ifs <;> decide
    refine (Nat.add_le_add (le_refl (limit i)) (Nat.mul_le_mul_right (limit i) b)).trans ?_
    unfold limit
    rw [show i+1+min (i+1) 4 = i+min i 4+2 by omega,pow_add]
    exact le_of_eq (by ring)
  · have b : rateN p i ≤ 2 := by unfold rateN; split_ifs <;> omega
    refine (Nat.add_le_add (le_refl (limit i)) (Nat.mul_le_mul_right (limit i) b)).trans ?_
    unfold limit
    rw [show i+1+min (i+1) 4 = i+min i 4+1 by omega,pow_succ]
    exact le_of_eq (by ring)

-- Extend the Packed.spec induction with the restricted-grid digit bound.
theorem expand (p : Profile) (hp : p.high+p.mid ≤ 4) (i : ℕ) (hi : i < 45)
    (prev : ∀ d, digit (poly p i) d ≤ limit i) (d : ℕ) :
    digit (poly p (i+1)) d =
      digit (poly p i) d + rateN p i * digit (poly p i * radix) d ∧
    digit (poly p (i+1)) d ≤ limit (i+1) := by
  have step (j : ℕ) :
      digit (poly p i) j + rateN p i * digit (poly p i * radix) j ≤ limit (i+1) := by
    have c : digit (poly p i * radix) j ≤ limit i := by
      cases j with
      | zero => rw [first]; exact Nat.zero_le _
      | succ j => rw [shifted]; exact prev j
    exact (Nat.add_le_add (prev j) (Nat.mul_le_mul_left _ c)).trans (grow p hp i)
  have small (j : ℕ) := (step j).trans_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 3)
      (show i+1+min (i+1) 4 ≤ 49 by omega)).trans_lt (by decide : 3^49 < radix))
  rw [poly, show poly p i * (1 + rateN p i * radix) =
    poly p i + rateN p i * (poly p i * radix) by ring, lin _ _ _ small]
  exact ⟨rfl, step d⟩

theorem bounded (p : Profile) (hp : p.high+p.mid ≤ 4) (i : ℕ) (hi : i ≤ 45) (d : ℕ) :
    digit (poly p i) d ≤ limit i := by
  induction i generalizing d with
  | zero =>
    cases d with
    | zero => rw [poly]; decide
    | succ d => rw [poly, unit_digit]; exact Nat.zero_le _
  | succ i ih => exact (expand p hp i hi (ih (by omega)) d).2

theorem spec (p : Profile) (hp : p.high+p.mid ≤ 4) (i : ℕ) (hi : i ≤ 45) (d : ℕ) :
    ((digit (poly p i) d * fact d : ℕ) : ℚ) = p.coeff i d * 2048^d := by
  induction i generalizing d with
  | zero =>
    cases d with
    | zero => rw [poly, head_digit, Nat.mod_eq_of_lt (by decide : 1 < radix)]; simp [fact, Profile.coeff]
    | succ d => simp [poly, unit_digit, Profile.coeff]
  | succ i ih =>
    have le : i ≤ 45 := by omega
    rw [(expand p hp i hi (bounded p hp i le) d).1]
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

#print axioms grow
#print axioms expand
#print axioms bounded
#print axioms spec
end Uniform2754.ProfileFit.Packed.Heavy
