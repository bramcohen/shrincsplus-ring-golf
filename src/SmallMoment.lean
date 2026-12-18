import SmallWindow
namespace Short2755.Primary.RootGame.Small
open Windows Coverage Credit RateAudit Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 5000
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ}

theorem localEarly {w : Row} (op : 0 < w.lo) (ht : 0 < w.theta) {q : ℕ} (lo : w.lo ≤ q) (hi : q ≤ w.hi)
    {m : ℚ} (nn : 0 ≤ m) (hm : m ≤ w.second) :
    1/2^367 + (w.theta*(q*s + q*s*(q*s)) + (1/w.theta)*m) ≤ q*early131 w := by
  have hp : 0 < (w.lo : ℚ) := by exact_mod_cast op
  have hl : (w.lo : ℚ) ≤ q := by exact_mod_cast lo
  have hh : (q : ℚ) ≤ w.hi := by exact_mod_cast hi
  have hs : 0 ≤ s := by unfold s; positivity
  have hw := nn.trans hm
  have c : w.second/w.theta + 1/2^367 ≤ q*((w.second/w.theta + 1/2^367)/w.lo) := by
    rw [mul_div_assoc',le_div_iff₀ hp,mul_comm (w.second/w.theta + _)]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have u := mul_le_mul_of_nonneg_left hh (show 0 ≤ w.theta*q*s^2 by positivity)
  have v := div_le_div_of_nonneg_right hm ht.le
  unfold early131
  rw [mul_add (q:ℚ)]
  rw [show (1/w.theta)*m = m/w.theta by ring]
  linarith only [c,u,v]

theorem momentAt (first : Row) (windowOK : 0 < first.lo ∧ 0 < first.theta ∧ first.hi ≤ tightG.hi)
    (ek : first.k = tightG.k) (ec : first.cap = tightG.cap) (a : FactorialCount μ q)
    (z : I → ℚ) (hz : μ.ev (fun i => (z i)^2) ≤ first.second)
    (lo : first.lo ≤ q) (hi : q ≤ first.hi) :
    μ.ev (fmCost a first z) ≤ q*early131 first := by
  let v : ℚ := 1/2^first.k
  have hv : 0 ≤ v := by unfold v; positivity
  have ht := windowOK.2.1
  have p (i : I) : fmCost a first z i ≤
      (1+v)^(a.n i)/(1+v)^(first.cap+1) +
        (first.theta*(a.n i : ℚ)^2 + (1/first.theta)*(z i)^2) := by
    unfold fmCost
    split
    next h =>
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by linarith) h
    next h =>
      apply le_add_of_nonneg_of_le (by positivity)
      field_simp
      nlinarith only [sq_nonneg (first.theta*(a.n i : ℚ)-z i)]
  have nn : 0 ≤ μ.ev (fun i => (z i)^2) :=
    sum_nonneg fun i _ => mul_nonneg (μ.pos i) (sq_nonneg _)
  apply (mono μ p).trans
  rw [add,div,add,mul,mul]
  apply le_trans _ (localEarly windowOK.1 ht lo hi nn hz)
  unfold v at *
  rw [ek] at hv
  rw [ek,ec]
  exact add_le_add ((div_le_div_of_nonneg_right (a.gen hv) (by positivity)).trans
    (tailBound (checked .equal tightG (by simp [tightTable])) (hi.trans windowOK.2.2))) (add_le_add (mul_le_mul_of_nonneg_left a.stats.2 ht.le) le_rfl)

theorem smallMoment (a : FactorialCount μ q)
    (z : I → ℚ) (hz : μ.ev (fun i => (z i)^2) ≤ first.second)
    (lo : first.lo ≤ q) (hi : q ≤ first.hi) :
    μ.ev (fmCost a first z) ≤ q*early131 first :=
  momentAt first windowOK rfl rfl a z hz lo hi

#print axioms smallMoment
end
end Short2755.Primary.RootGame.Small
