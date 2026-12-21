import Uniform2754ChainRepairGapSiteCap

/-! Rank the possible follow rates in units of 1/2048. A layer with c hits
uses the first min c k places. The terminal layer covers all slower rates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 1800000

def weight (j i : ℕ) := 2^(j-i)

theorem decreasing (j : ℕ) : Antitone (weight j) := by
  intro i l h
  exact Nat.pow_le_pow_right (by decide) (by omega : j-l ≤ j-i)

theorem positive (j i : ℕ) : 1 ≤ weight j i := by
  unfold weight
  exact Nat.one_le_pow _ _ (by decide)

def bill (c : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, k => k
  | m+1, i, k => min k (c i) * weight j i + bill c j m (i+1) (k-c i)

def surplus (c : ℕ → ℕ) (j m i b : ℕ) :=
  ∑ r ∈ range m, c (i+r) * (weight j (i+r)-b)

theorem zero_tail (c : ℕ → ℕ) (j m i b : ℕ) (h : weight j i ≤ b) :
    surplus c j m i b = 0 := by
  exact sum_eq_zero fun r _ => by
    rw [Nat.sub_eq_zero_of_le ((decreasing j (Nat.le_add_right i r)).trans h),mul_zero]

theorem dual (c : ℕ → ℕ) (j m i k : ℕ) :
    ∃ b, 1 ≤ b ∧ b ≤ weight j i ∧
      k*b + surplus c j m i b = bill c j m i k := by
  induction m generalizing i k with
  | zero => exact ⟨1,le_rfl,positive j i,by simp [surplus,bill]⟩
  | succ m ih =>
    have e (b : ℕ) : surplus c j (m+1) i b =
        c i * (weight j i-b) + surplus c j m (i+1) b := by
      unfold surplus
      rw [sum_range_succ',add_comm]
      simp [Nat.add_assoc,Nat.add_comm 1]
    have z (i : ℕ) : bill c j m i 0 = 0 := by
      clear ih e
      induction m generalizing i with
      | zero => rfl
      | succ m ih => simp [bill,ih]
    have mono := decreasing j (Nat.le_succ i)
    by_cases h : k ≤ c i
    · refine ⟨weight j i,positive _ _,le_rfl,?_⟩
      have t := zero_tail c j m (i+1) _ mono
      rw [e,bill,min_eq_left h,Nat.sub_eq_zero_of_le h,z]
      simp [t]
    obtain ⟨b,l,u,v⟩ := ih (i+1) (k-c i)
    have le := u.trans mono
    refine ⟨b,l,le,?_⟩
    rw [e,bill,min_eq_right (le_of_not_ge h),← v]
    have a := congrArg (fun n => n*b) (Nat.add_sub_of_le (le_of_not_ge h))
    have f := congrArg (fun n => c i*n) (Nat.add_sub_of_le le)
    simp only [Nat.add_mul,Nat.mul_add] at a f
    omega

#print axioms dual
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Grouped.Rank
