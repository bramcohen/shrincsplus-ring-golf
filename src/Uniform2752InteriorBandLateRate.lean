import Uniform2752InteriorBandLateForest
import Uniform2752InteriorBandRates
import Uniform2752InteriorBandRoundPrice

/-! The integer complete-cover loop computes the rounded price
of the subtree recurrence, with its separate endpoint rule. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.EndTree
open Uniform2752InteriorBandRates (complete)
set_option autoImplicit false

def update (D r : ℕ) (v : ℕ × ℕ) (_ : ℕ) :=
  let a := v.1
  let b := v.2
  (r*r*r*b*b + 2*r*r*a*b*D + a*a*D*D*D, D*D*r*b*b)

def pair (D r h : ℕ) := (List.range h).foldl (update D r) (0,1)

theorem pair_eq (D r h : ℕ) (d : 0 < D) (p : 0 < r) :
    0 < (pair D r h).2 ∧ value (r / (D:ℚ)) h = ((pair D r h).1 : ℚ) / (pair D r h).2 := by
  induction h with
  | zero => simp [pair,value]
  | succ h ih =>
    have e : pair D r (h+1) = update D r (pair D r h) h := by
      simp [pair,List.range_succ]
    rw [e,value,ih.2]
    have b := ih.1
    dsimp only [update]
    refine ⟨by positivity,?_⟩
    push_cast
    field_simp

theorem ceil_price (a b C : ℕ) (pb : 0 < b) (pc : 0 < C) :
    (a : ℚ) / b ≤ (Uniform2752InteriorBandRates.cdiv (C*a) b : ℚ) / C := by
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_comm,← Nat.cast_mul]
  exact Sieve.Later.Fees.round_up _ _ pb

theorem fee_le (C D h r : ℕ) (pc : 0 < C) (pd : 0 < D) (pr : 0 < r) :
    fee h (r / (D:ℚ)) ≤ (complete C D h r : ℚ) / C := by
  rw [fee,complete]
  split
  · exact ceil_price _ _ _ pd pc
  obtain ⟨pos,eq⟩ := pair_eq D r h pd pr
  rw [eq]
  exact ceil_price _ _ _ pos pc

#print axioms fee_le
end Short2755.Primary.RootGame.Alias29.Contacts.EndTree
