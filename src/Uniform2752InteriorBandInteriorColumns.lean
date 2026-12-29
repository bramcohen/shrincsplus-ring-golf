import Uniform2752InteriorBandRho

/-! Column cap for any nonnegative scaling of the first-marker
excesses. A contributing site must reach the indicated frame residue. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false

variable {i d n : ℕ} {x y z : ℤ}

variable {N : ℕ} {w : Fin N → ℚ} {c : ℚ}

def Supports (i n : ℕ) (y : ℤ) (w : Fin N → ℚ) (c : ℚ) : Prop :=
  ∀ j, w j ≠ 0 → 0 < (j.val : ℤ) ∧ (j.val : ℤ) < size i ∧
    ∃ d, n = i+d+2 ∧ d ≤ 9 ∧ reaches (1024+j.val) (d+1) y ∧
      w j ≤ (2^(10-d) - 1) * c

theorem column (hi : i ≤ 8) (lo : 10 ≤ n) (dest : n = 10 → 1536 ≤ y ∧ y ≤ 2048)
    (c0 : 0 ≤ c) (support : Supports i n y w c) :
    ∑ j, w j ≤ (2^(i+1) - 1) * (rho n * c) := by
  let S := univ.filter fun j => w j ≠ 0
  have eq : ∑ j, w j = ∑ j ∈ S, w j :=
    (sum_subset (subset_univ S) (fun j _ out => by simpa [S] using out)).symm
  rw [eq]
  by_cases h : S.Nonempty
  · obtain ⟨j,hj⟩ := h
    obtain ⟨pos,lt,d,e,lag,r,_⟩ := support j (mem_filter.mp hj).2
    have n11 : 11 ≤ n := by
      by_contra! hn
      have en : n = 10 := by omega
      exact ten (en.symm.trans e) pos lt (dest en) r
    have all (k : Fin N) (hk : k ∈ S) : 0 < (k.val : ℤ) ∧ (k.val : ℤ) < size i ∧
        reaches (1024+k.val) (d+1) y ∧ w k ≤ (2^(10-d)-1)*c := by
      obtain ⟨a,b,t,et,_,r',p⟩ := support k (mem_filter.mp hk).2
      rw [show d = t by omega]
      exact ⟨a,b,r',p⟩
    have card : (S.card : ℚ) ≤ 2^(n-12) := by
      exact_mod_cast count S e (fun k hk => ⟨(all k hk).1,(all k hk).2.1,(all k hk).2.2.1⟩)
    refine le_trans (sum_le_sum fun k hk => (all k hk).2.2.2) ?_
    rw [sum_const,nsmul_eq_mul]
    have nn : (0:ℚ) ≤ 2^(10-d)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    refine (mul_le_mul card (mul_le_mul_of_nonneg_right (ratio e n11 hi lag) c0)
      (mul_nonneg nn c0) (by positivity)).trans ?_
    rw [rho,if_neg (by omega)]
    exact le_of_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (mul_nonneg (rho_nonneg _) c0)

#print axioms column
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
