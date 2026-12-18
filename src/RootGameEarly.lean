import RootGameMean
namespace Short2755.Primary.RootGame
open Windows Coverage Credit RateAudit Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ}

-- Only conditional on the count so far. Other coordinates can depend on the past.
structure Count (μ : Law I) (q : ℕ) where
  n : ℕ → I → ℕ
  zero : ∀ i, n 0 i = 0
  step : ∀ j < q, ∀ i, n (j+1) i = n j i ∨ n (j+1) i = n j i + 1
  rate : ∀ j < q, ∀ f : ℕ → ℚ, (∀ k, 0 ≤ f k) →
    μ.ev (fun i => f (n j i) * ((n (j+1) i : ℚ) - n j i)) ≤
      s * μ.ev (fun i => f (n j i))

theorem sp : 0 ≤ s := by unfold s; positivity

theorem Count.stats (a : Count μ q) (j : ℕ) (hj : j ≤ q) :
    μ.ev (fun i => (a.n j i : ℚ)) ≤ j*s ∧
    μ.ev (fun i => (a.n j i : ℚ)^2) ≤ j*s+(j*s)*(j*s) := by
  induction j with
  | zero => simp only [a.zero,Nat.cast_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),const,add_zero,le_refl,and_self]
  | succ j ih =>
    obtain ⟨m,v⟩ := ih (by omega)
    have p := a.rate j hj (fun _ => 1) (by intros; norm_num)
    simp only [one_mul,sub,const,mul_one] at p
    have r := a.rate j hj (fun k => 2*k+1) (by intro k; positivity)
    have z : (fun i => (2*(a.n j i : ℚ)+1)*((a.n (j+1) i : ℚ)-a.n j i)) =
        (fun i => (a.n (j+1) i : ℚ)^2 - (a.n j i : ℚ)^2) := by
      funext i
      rcases a.step j hj i with h|h <;> rw [h] <;> push_cast <;> ring
    rw [z,sub,add,mul,const] at r
    push_cast
    exact ⟨by linarith only [m,p],by nlinarith only [v,r,mul_le_mul_of_nonneg_left m sp,sq_nonneg s]⟩

theorem Count.gen (a : Count μ q) {v : ℚ} (hv : 0 ≤ v) (j : ℕ) (hj : j ≤ q) :
    μ.ev (fun i => (1+v)^(a.n j i)) ≤ (1+s*v)^j := by
  induction j with
  | zero => simp only [a.zero,pow_zero,const,le_refl]
  | succ j ih =>
    have p := a.rate j hj (fun k => (1+v)^k) (by intro k; positivity)
    have z : (fun i => (1+v)^(a.n (j+1) i)) =
        (fun i => (1+v)^(a.n j i) + v*((1+v)^(a.n j i)*((a.n (j+1) i : ℚ)-a.n j i))) := by
      funext i
      rcases a.step j hj i with h|h
      · rw [h]; ring
      · rw [h,pow_succ]; push_cast; ring
    rw [z,add,mul,pow_succ]
    have := sp
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left p hv]

def earlyCost (a : Count μ q) (w : Row) (z : I → ℚ) (i : I) : ℚ :=
  if w.cap < a.n q i then 1 else 2*(a.n q i : ℚ)*z i

theorem earlyBound (a : Count μ q) {w : Row} (ok : OK .equal w)
    (z : I → ℚ) (hz : μ.ev (fun i => (z i)^2) ≤ w.second)
    (lo : w.lo ≤ q) (hi : q ≤ w.hi) :
    μ.ev (earlyCost a w z) ≤ q*early131 w := by
  let v : ℚ := 1/2^w.k
  have hv : 0 ≤ v := by unfold v; positivity
  have ht := ok.2.2.2.2.2.2.1
  have p (i : I) : earlyCost a w z i ≤
      (1+v)^(a.n q i)/(1+v)^(w.cap+1) +
        (w.theta*(a.n q i : ℚ)^2 + (1/w.theta)*(z i)^2) := by
    unfold earlyCost
    split
    next h =>
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ (by linarith) h
    next h =>
      apply le_add_of_nonneg_of_le (by positivity)
      field_simp
      nlinarith only [sq_nonneg (w.theta*(a.n q i : ℚ)-z i)]
  have nn : 0 ≤ μ.ev (fun i => (z i)^2) :=
    sum_nonneg fun i _ => mul_nonneg (μ.pos i) (sq_nonneg _)
  apply (mono μ p).trans
  rw [add,div,add,mul,mul]
  apply le_trans _ (early ok lo hi nn hz)
  exact add_le_add ((div_le_div_of_nonneg_right (a.gen hv q le_rfl) (by positivity)).trans
    (tailBound ok hi)) (add_le_add (mul_le_mul_of_nonneg_left (a.stats q le_rfl).2 ht.le) le_rfl)
#print axioms earlyBound
end
end Short2755.Primary.RootGame
