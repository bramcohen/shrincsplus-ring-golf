import Uniform2752InteriorBandFanoutLags

/-! Exact decomposition used by the path maximum. Lag nine is
part of the joint value in the guard case. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def early (A : ℕ → Prices) (guard : Bool) :=
  (if guard then 3 * A 9 0 + 7 * A 9 1 else 0) +
    (A 10 0 + 3 * A 10 1 + A 11 1)

def joint (A : ℕ → Prices) (guard : Bool) (z : ℕ → ℤ) :=
  (if guard then linear (A 9) 9 (z 9) else 0) +
    ∑ n ∈ Ico 10 14, linear (A n) n (z n)

theorem gross_sum (A : ℕ → Prices) (g : Bool) (z : ℕ → ℤ) :
    ∑ n ∈ lags g, gross (A n) g n (z n) = early A g + joint A g z +
      ∑ n ∈ Ico 14 20, linear (A n) n (z n) := by
  have tail : ∑ n ∈ Ico 14 20, gross (A n) g n (z n) =
      ∑ n ∈ Ico 14 20, linear (A n) n (z n) := by
    refine sum_congr rfl fun n hn => ?_
    have le := (mem_Ico.mp hn).1
    have a : n ≠ 9 := by omega
    have b : n ≠ 10 := by omega
    have c : n ≠ 11 := by omega
    simp [gross,directRate,outerRate,a,b,c]
  unfold lags
  rw [← sum_Ico_consecutive (fun n => gross (A n) g n (z n)) (show (if g then 9 else 10 : ℕ) ≤ 14 by cases g <;> decide)
    (show (14:ℕ) ≤ 20 by decide),tail]
  congr 1
  have ten : Ico (10:ℕ) 14 = {10,11,12,13} := by decide
  have nine : Ico (9:ℕ) 14 = {9,10,11,12,13} := by decide
  cases g <;> norm_num [early,joint,ten,nine,gross,directRate,outerRate] <;> ring

theorem path_bound (A : ℕ → Prices) (g : Bool) (z : ℕ → ℤ)
    (J : ℚ) (F : ℕ → ℚ) (hj : joint A g z ≤ J)
    (hf : ∀ n ∈ Ico 14 20, linear (A n) n (z n) ≤ F n) :
    ∑ n ∈ lags g, gross (A n) g n (z n) ≤
      early A g + J + ∑ n ∈ Ico 14 20, F n := by
  rw [gross_sum]
  exact add_le_add (add_le_add le_rfl hj) (sum_le_sum hf)

#print axioms path_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
