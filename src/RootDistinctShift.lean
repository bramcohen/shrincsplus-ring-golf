import RootDistinctPair
namespace Short2755.Primary.RootGame.Distinct
open Windows RateAudit Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable section

def rho : ℚ := Z/(Zm:ℚ)
def loss : ℚ := 1/4000000000000000

variable {p q : ℚ} {f : ℕ → ℚ}

theorem increase (hp : Safe p) (hq : Safe q) (hf : Good f)
    (a : p ≤ q) (b : q ≤ rho*p) (n i : ℕ) :
    rho^i * single q f n i ≤ rho^28 * single p f n i := by
  have hr : 1 ≤ rho := by decide +kernel
  have hh : 0 ≤ rho := by decide +kernel
  induction n generalizing i with
  | zero =>
    simp only [single]
    by_cases h : i ≤ 28
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr h) (hf.nn i)
    simp [hf.cut i (by omega)]
  | succ n ih =>
    rw [single,single]
    have e := mul_le_mul (show 1-q ≤ 1-p by linarith) (ih i)
      (mul_nonneg (pow_nonneg hh _) (pos hq hf _ _)) (by linarith [hp.hi])
    have d := mul_le_mul_of_nonneg_right b (mul_nonneg (pow_nonneg hh i) (pos hq hf n (i+1)))
    have c := mul_le_mul_of_nonneg_left (ih (i+1)) hp.lo
    rw [pow_succ] at c
    linarith only [e,d,c]

theorem decrease (hp : Safe p) (hq : Safe q) (hf : Good f)
    (a : p ≤ q) (b : (1-loss)*(1-p) ≤ 1-q) (n i : ℕ)
    (hn : n ≤ 1200000000000) :
    (1-n*loss)*single p f n i ≤ single q f n i := by
  have hl : 0 ≤ loss := by decide +kernel
  induction n generalizing i with
  | zero => simp [single]
  | succ n ih =>
    rw [single,single]
    have nn : n ≤ 1200000000000 := by omega
    have z : (0:ℚ) ≤ 1-n*loss := by
      have r : (n:ℚ) ≤ 1200000000000 := by exact_mod_cast nn
      unfold loss; linarith
    have d := mul_le_mul b (ih i nn) (mul_nonneg z (pos hp hf _ _)) (by linarith [hq.hi])
    have e := mul_le_mul a (ih (i+1) nn) (mul_nonneg z (pos hp hf _ _)) hq.lo
    have u := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℚ) by positivity) (sq_nonneg loss))
      (mul_nonneg (by linarith [hp.hi] : 0 ≤ 1-p) (pos hp hf n i))
    have v := mul_nonneg hl (mul_nonneg hp.lo (pos hp hf n (i+1)))
    push_cast
    linarith only [d,e,u,v]

def rate (w : ℚ) (t : Fin 3) := (slot t : ℚ)/w
theorem control {w : ℚ} (wl : Zm ≤ w) (wu : w ≤ Z) (t : Fin 3) :
    Safe (rate w t) ∧ rate Z t ≤ rate w t ∧ rate w t ≤ rho*rate Z t ∧
    (1-loss)*(1-rate Z t) ≤ 1-rate w t := by
  have hz : (0:ℚ) < Zm := by decide +kernel
  have lb : rate Z t ≤ rate w t :=
    div_le_div_of_nonneg_left (by positivity) (hz.trans_le wl) wu
  have ub : rate w t ≤ rate Zm t :=
    div_le_div_of_nonneg_left (by positivity) hz wl
  have exacts : 0 ≤ rate Z t ∧ rate Zm t ≤ 1/2 ∧ 1 ≤ gam*(1-rate Zm t) ∧
      rate Zm t ≤ rho*rate Z t ∧ (1-loss)*(1-rate Z t) ≤ 1-rate Zm t := by
    fin_cases t <;> decide +kernel
  obtain ⟨e,h,a,b,c⟩ := exacts
  have tg : 0 ≤ gam := by decide +kernel
  exact ⟨⟨e.trans lb,ub.trans h,a.trans (mul_le_mul_of_nonneg_left (by linarith) tg)⟩,
    lb,ub.trans b,by linarith⟩

theorem duration (w : Row) (hw : w ∈ tightTable) : 2^40 + w.cap ≤ 1200000000000 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms increase
#print axioms decrease
#print axioms control
#print axioms duration
end
end Short2755.Primary.RootGame.Distinct
