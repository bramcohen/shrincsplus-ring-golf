import RootGameEarly
namespace Short2755.Primary.RootGame
open Windows Coverage Credit RateAudit Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ}

/-- Terminal factorial moments. No assumption on the pointwise hazard of a query. -/
structure FactorialCount (μ : Law I) (q : ℕ) where
  n : I → ℕ
  bounded : ∀ i, n i ≤ q
  moments : ∀ j, μ.ev (fun i => ((n i).choose j : ℚ)) ≤ (q.choose j : ℚ)*s^j

namespace FactorialCount

theorem two (k : ℕ) : (k:ℚ)^2 = k + 2*(k.choose 2:ℚ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show (k+1).choose 2 = k + k.choose 2 by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]]
    push_cast
    linarith

theorem stats (a : FactorialCount μ q) :
    μ.ev (fun i => (a.n i : ℚ)) ≤ q*s ∧
    μ.ev (fun i => (a.n i : ℚ)^2) ≤ q*s+(q*s)*(q*s) := by
  have h := a.moments 1
  simp only [Nat.choose_one_right,pow_one] at h
  refine ⟨h,?_⟩
  simp only [two,add,mul]
  have h2 := mul_le_mul_of_nonneg_right (two q).le (sq_nonneg s)
  have e := congrArg (fun y : ℚ => y*s^2) (two q)
  change (q:ℚ)^2*s^2 = _ at e
  linarith only [h,a.moments 2,e,mul_nonneg (Nat.cast_nonneg (α:=ℚ) q) (sq_nonneg s)]

theorem expand (v : ℚ) (k : ℕ) (hk : k ≤ q) :
    (1+v)^k = ∑ j ∈ range (q+1), v^j * (k.choose j : ℚ) := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one]
  apply sum_subset (range_mono (Nat.succ_le_succ hk))
  intro j _ hj
  simp only [mem_range] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega : k < j)]
  simp

theorem gen (a : FactorialCount μ q) {v : ℚ} (hv : 0 ≤ v) :
    μ.ev (fun i => (1+v)^(a.n i)) ≤ (1+s*v)^q := by
  rw [expand (s*v) q le_rfl]
  simp only [fun i => expand v (a.n i) (a.bounded i),Law.ev,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (a.moments j) (pow_nonneg hv j)
  rw [Law.ev,mul_sum] at h
  simp only [mul_left_comm (μ.wt _) (v^j)] 
  exact h.trans_eq (by rw [mul_pow];ring)
end FactorialCount

def fmCost (a : FactorialCount μ q) (w : Row) (z : I → ℚ) (i : I) : ℚ :=
  if w.cap < a.n i then 1 else 2*(a.n i : ℚ)*z i

theorem fmBound (a : FactorialCount μ q) {w : Row} (ok : OK .equal w)
    (z : I → ℚ) (hz : μ.ev (fun i => (z i)^2) ≤ w.second)
    (lo : w.lo ≤ q) (hi : q ≤ w.hi) :
    μ.ev (fmCost a w z) ≤ q*early131 w := by
  let v : ℚ := 1/2^w.k
  have hv : 0 ≤ v := by unfold v; positivity
  have ht := ok.2.2.2.2.2.2.1
  have p (i : I) : fmCost a w z i ≤
      (1+v)^(a.n i)/(1+v)^(w.cap+1) +
        (w.theta*(a.n i : ℚ)^2 + (1/w.theta)*(z i)^2) := by
    unfold fmCost
    split
    next h =>
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by linarith) h
    next h =>
      apply le_add_of_nonneg_of_le (by positivity)
      field_simp
      nlinarith only [sq_nonneg (w.theta*(a.n i : ℚ)-z i)]
  have nn : 0 ≤ μ.ev (fun i => (z i)^2) :=
    sum_nonneg fun i _ => mul_nonneg (μ.pos i) (sq_nonneg _)
  apply (mono μ p).trans
  rw [add,div,add,mul,mul]
  apply le_trans _ (early ok lo hi nn hz)
  exact add_le_add ((div_le_div_of_nonneg_right (a.gen hv) (by positivity)).trans
    (tailBound ok hi)) (add_le_add (mul_le_mul_of_nonneg_left a.stats.2 ht.le) le_rfl)

#print axioms fmBound
end
end Short2755.Primary.RootGame
