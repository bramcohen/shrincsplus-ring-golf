import Uniform2754ChainScalarProofWindow
namespace Uniform2754.ChainScalarProof
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

abbrev Table := ℕ → ℕ → ℚ

/-- The physical census in EndReview (ordered coefficient convention). -/
def price (T : Table) (q : ℕ) :=
  ∑ k ∈ range (q+1), ∑ h ∈ range (q+1-k),
    T k h * q.descFactorial (k+h) / (k.factorial * (2048:ℚ)^(k+h))

def short (R : Rates) (k : ℕ) :=
  ∑ j ∈ range (11-k), ∑ l ∈ range (11-(k+j)),pair R k j l

def long (R : Rates) (k : ℕ) :=
  ∑ i ∈ range 67, ∑ j ∈ range (i+11+1-k),pair R k j (i+11-k-j)

theorem short_eq (R : Rates) : (∑ k ∈ range 78, short R k) = window R := by
  have e : (∑ k ∈ range 11, short R k) = ∑ k ∈ range 78, short R k := by
    refine sum_subset (range_mono (by decide)) ?_
    intro k _ hk
    have z : 11-k=0 := by simp at hk; omega
    simp [short,z]
  rw [←e]
  apply sum_congr rfl
  intro k _
  unfold short pair
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum]
  apply congrArg (eg x k * ·)
  unfold run
  simp_rw [mul_sum]
  exact sum_comm

theorem long_eq (R : Rates) : (∑ k ∈ range 78, long R k) = overflow R := by
  unfold long overflow
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  symm
  apply Eq.trans (b := ∑ k ∈ range (i+11+1),∑ j ∈ range (i+11+1-k),pair R k j (i+11-k-j))
  · apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [show i+11-k+1 = i+11+1-k by omega]
  refine sum_subset (f:=fun k => ∑ j ∈ range (i+11+1-k), pair R k j (i+11-k-j)) (range_mono (show i+11+1 ≤ 78 by omega)) ?_
  intro k _ hk
  have z : i+11+1-k=0 := by simp at hk; omega
  simp [z]

/-- Local analytic input after weighting each new assignment at x. Only
the two direct word counts are truncated here. -/
def Project (T : Table) (R : Rates) :=
  ∀ k ≤ 77, eg x k * (∑ h ∈ range (78-k), T k h * x^h) ≤ short R k + long R k

theorem price_le {T : Table} (nn : ∀ k h, k+h ≤ 77 → 0 ≤ T k h)
    {R : Rates} (u : Project T R) (q : ℕ) (hq : q ≤ 77) :
    price T q ≤ window R + overflow R := by
  rw [←short_eq,←long_eq,←sum_add_distrib]
  have p := xp
  have incl : range (q+1) ⊆ range 78 := range_mono (by omega)
  apply le_trans (b := ∑ k ∈ range 78, eg x k * (∑ h ∈ range (78-k), T k h * x^h))
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg incl ?_)
    · apply sum_le_sum
      intro k hk
      rw [mul_sum]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show q+1-k ≤ 78-k by omega)) ?_)
      · apply sum_le_sum
        intro h hh
        have := mem_range.mp hh
        have nt := nn k h (by omega)
        calc
          _ = T k h / k.factorial * (q.descFactorial (k+h) / (2048:ℚ)^(k+h)) := by ring
          _ ≤ T k h / k.factorial * x^(k+h) :=
            mul_le_mul_of_nonneg_left (freeFactor q _ hq) (by positivity)
          _ = _ := by rw [pow_add,eg]; ring
      · intro h hh _
        have := mem_range.mp hh
        exact mul_nonneg (egNN _) (mul_nonneg (nn k h (by omega)) (by positivity))
    · intro k hk _
      apply mul_nonneg (egNN _)
      apply sum_nonneg
      intro h hh
      have := mem_range.mp hh
      exact mul_nonneg (nn k h (by omega)) (by positivity)
  apply sum_le_sum
  intro k hk
  exact u k (Nat.le_of_lt_succ (mem_range.mp hk))

theorem endReview {T : Table} (nn : ∀ k h, k+h ≤ 77 → 0 ≤ T k h)
    {R : Rates} (u : Project T R) (a : Upper R) {G : Kernel}
    (q : Quoted R G) (m : Matches G) :
    ∀ n ≤ 77, price T n < 1/2^25 :=
  fun n h => lt_of_le_of_lt (price_le nn u n h) (priced a q m)

#print axioms endReview
end Uniform2754.ChainScalarProof
