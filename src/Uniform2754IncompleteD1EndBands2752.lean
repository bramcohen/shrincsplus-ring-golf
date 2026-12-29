import Uniform2754IncompleteStored
import Uniform2754IncompleteD1EndPricing2752

/-! End vectors shared across exponent bands. See docs/reduction/D1EndBands2752.md. -/
namespace Uniform2754.IncompleteRows.EndBands2752
open Finset BlockFold IncompleteWord IncompleteEndFold IncompleteLaw
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

variable (R : Roots)

def band (a l u : ℕ) : Prices :=
  fun i => price R a (if a < i then l else u) i

variable (mono : ∀ n, Monotone (R.up n))
include mono in
theorem price_le (a l u e : ℕ) (lo : l ≤ e) (hi : e ≤ u) :
    price R a e ≤ band R a l u := by
  intro i
  refine ⟨le_rfl, ?_⟩
  simp only [band, price]
  apply mono
  apply div_le_div_of_nonneg_left zero_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  split
  · rename_i h
    simp only [Nat.sub_eq_zero_of_le h.le, Nat.min_zero, Nat.mul_zero, add_zero]
    exact Nat.mul_le_mul_right _ lo
  rename_i h
  simp only [Nat.sub_eq_zero_of_le (le_of_not_gt h), Nat.mul_zero, zero_add]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hi _)

include mono in
theorem shared (rho : ℕ → ℚ≥0) (b a l u : ℕ) (G : Vec End ℚ≥0)
    (upper : Reach kernel (stages rho b (band R a l u)) (seed (billOf fee) b (band R a l u)) G)
    (e : ℕ) (lo : l ≤ e) (hi : e ≤ u) :
    Reach kernel (Stored.stages R rho b a e)
      (guardSeed (billOf fee) (price R a e (44-b))) G :=
  transfer (billOf fee) rho b (price_le R mono a l u e lo hi) G upper

/-- Replace just the sixteen served vectors in an existing table. -/
def install (monoRoot : ∀ n, Monotone (R.up n)) (rho : ℕ → ℚ≥0) (fallback : Stored.Ends R rho)
    (F : ℕ → ℕ → Bool → Vec End ℚ≥0)
    (checked : ∀ b, b = 36 ∨ b = 40 → ∀ a ≤ 3, ∀ flag : Bool,
      let p := band R a (if flag then 4 else 6) (if flag then 4 else 8)
      Reach kernel (stages rho b p) (seed (billOf fee) b p) (F b a flag)) :
    Stored.Ends R rho where
  top b a e := if a ≤ 3 then F b a (decide (e = 4)) else fallback.top b a e
  checked := by
    intro b a e hb he
    by_cases ha : a ≤ 3
    · rw [if_pos ha]
      have cut : b = 36 ∨ b = 40 := by omega
      by_cases four : e = 4
      · subst e
        exact shared R monoRoot rho b a 4 4 _ (checked b cut a ha true) 4 le_rfl le_rfl
      rw [decide_eq_false four]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      exact shared R monoRoot rho b a 6 8 _ (checked b cut a ha false) e (by omega) (by omega)
    rw [if_neg ha]
    exact fallback.checked b a e hb he

#print axioms install
#print axioms price_le
#print axioms shared
end
end Uniform2754.IncompleteRows.EndBands2752
