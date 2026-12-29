import Uniform2752InteriorBandBinsPaid

/-! For one size, endpoint count and column the entire sum
over erased widths is paid by the low-gap rows. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Profile
open Uniform2752InteriorBandSieveRef (erasures)
open Uniform2752InteriorBandSieveBinsRef (keyIn maxGap)
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem lows (g i L : ℕ) (p : ℚ) (f : ℕ → ℚ) (stop : ∀ x, L < x → f x = 0) :
    bins (fun d => p * f (g-d)) i 0 =
      ∑ l ∈ range (L+1), p * (atLow g i l : ℚ) * f l := by
  rw [← erasures_eval]
  have e (l : ℕ) :
      p * (atLow g i l : ℚ) * f l =
      ∑ d ∈ range 129, if g-d = l then (erasures i d : ℚ) * (p*f l) else 0 := by
    rw [atLow,Nat.cast_sum,mul_sum,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    split
    · ring
    simp
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : g-d ≤ L
  · rw [sum_eq_single_of_mem (g-d) (mem_range.mpr (by omega))
      (fun l _ ne => if_neg ne.symm),if_pos rfl]
  rw [stop _ (by omega),mul_zero,mul_zero]
  exact (sum_eq_zero (fun l hl => if_neg (by have := mem_range.mp hl; omega))).symm

theorem paid_lows (i M b c : ℕ) (le : i ≤ M) (key : keyIn M b = true)
    (A : Finset (Finset Arc)) (valid : ∀ S ∈ A, Valid S)
    (mem : ∀ S ∈ A, group (M-i) b (missing S).card c (profile S))
    (enough : ∀ S ∈ A, i ≤ (missing S).card)
    (f : ℕ → ℚ) (pos : ∀ l, 0 ≤ f l) (stop : ∀ x, maxGap M b < x → f x = 0) :
    ∑ S ∈ A, bins (fun d => Family.premium S * f ((missing S).card-d)) i 0 ≤
      ∑ l ∈ range (maxGap M b + 1), (row i M b l c : ℚ) / 91 * f l := by
  simp_rw [lows _ _ _ _ f stop]
  rw [sum_comm]
  refine sum_le_sum fun l hl => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (paid_row i M b l c le key (Nat.le_of_lt_succ (mem_range.mp hl)) A valid mem enough) (pos l)

#print axioms paid_lows
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
