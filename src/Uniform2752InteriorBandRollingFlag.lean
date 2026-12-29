import Uniform2752InteriorBandRates

/-! Track the most recent three unresolved-slot indicators.
The final two blocks insert zeros, leaving just bit two at
the guard. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def rolling (y : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b+1 => (2 * rolling y b + (y b).toNat) % 8

theorem rolling_lt (y : Nat → Bool) (b : Nat) : rolling y b < 2^min 3 b := by
  induction b with
  | zero => simp [rolling]
  | succ b ih =>
    rw [rolling]
    have le : (y b).toNat ≤ 1 := by cases y b <;> decide
    by_cases h : 2 ≤ b
    · rw [Nat.min_eq_left (by omega : 3 ≤ b+1)]
      exact Nat.mod_lt _ (by decide)
    rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
    · change rolling y 0 < 1 at ih
      change _ < 2
      omega
    change rolling y 1 < 2 at ih
    change _ < 4
    omega

theorem rolling_bit (y : Nat → Bool) {d b : Nat} (hd : d < b) (hb : b-d ≤ 3) :
    rolling y b / 2^(b-d-1) % 2 = (y d).toNat := by
  have a : (y d).toNat ≤ 1 := by cases y d <;> decide
  have c : (y (d+1)).toNat ≤ 1 := by cases y (d+1) <;> decide
  have e : (y (d+2)).toNat ≤ 1 := by cases y (d+2) <;> decide
  rcases show b = d+1 ∨ b = d+2 ∨ b = d+3 by omega with rfl|rfl|rfl <;>
    simp only [rolling,Nat.add_sub_cancel_left] <;> omega

theorem rolling_take (sel : List (List Nat)) (y : Nat → Bool) {t : Nat} (ht : t ≤ 35)
    (live : y (t/4) = true) (b : Nat) :
    take sel b (rolling y b) t = sel.getD t zero10 := by
  rw [take,if_neg (by omega : ¬ t > 35)]
  dsimp only
  apply if_neg
  rintro ⟨a,c,e⟩
  rw [rolling_bit y a c,live] at e
  exact absurd e (by decide)

theorem rolling_guard (y : Nat → Bool) (z9 : y 9 = false) (z10 : y 10 = false) :
    (rolling y 10 = 0 ∨ rolling y 10 = 2 ∨ rolling y 10 = 4 ∨ rolling y 10 = 6) ∧
    (rolling y 11 = 0 ∨ rolling y 11 = 4) := by
  have e (b : Nat) : rolling y (b+1) = (2 * rolling y b + (y b).toNat) % 8 := rfl
  rw [e 10,e 9,z9,z10]
  simp only [Bool.toNat_false]
  omega

#print axioms rolling_take
#print axioms rolling_guard
end Uniform2752InteriorBandRates
