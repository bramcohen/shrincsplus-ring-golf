import Uniform2754HighSourceOrderedEventOrdForestGammaCheck
import Uniform2754HighSourceOrderedEventOrdGasInduction

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
noncomputable section
set_option maxHeartbeats 1200000

open RunChain Finset

theorem normalizer_rest (h : Bool) (d : Schedule)
    (step : ∀ i : Fin 31, d.gamma (i.val+11) ≤ (gammaN h (i.val+11) : ℝ) / G) :
    d.normalizer 31 10 ≤ (gammaCap h : ℝ) / 100000 := by
  have aux (n : ℕ) (hn : n ≤ 31) :
      d.normalizer n 10 ≤ (gammaProd h n : ℝ) / (G : ℝ)^n := by
    induction n with
    | zero => simp [Schedule.normalizer,gammaProd]
    | succ n ih =>
      rw [Schedule.normalizer,prod_range_succ,gammaProd,Nat.cast_mul,pow_succ,
        ← div_mul_div_comm]
      have v := step ⟨n,hn⟩
      change d.gamma (n+11) ≤ (gammaN h (n+11) : ℝ) / G at v
      rw [show 10+n+1 = n+11 by omega,show 11+n = n+11 by omega]
      exact mul_le_mul (ih (by omega)) v (zero_le_one.trans (d.gamma_one _)) (by positivity)
  refine (aux 31 le_rfl).trans ?_
  rw [div_le_div_iff₀ (by norm_num [G]) (by norm_num)]
  exact_mod_cast gammaProd_bound h

theorem normalizer_le (h : Bool) (d : Schedule)
    (first : d.gamma 10 ≤ 1)
    (step : ∀ i : Fin 31, d.gamma (i.val+11) ≤ (gammaN h (i.val+11) : ℝ) / G) :
    d.normalizer 32 9 ≤ (gammaCap h : ℝ) / 100000 := by
  rw [show 32 = 31+1 by rfl,d.normalizer_succ]
  simpa only [one_mul] using
    mul_le_mul first (normalizer_rest h d step) (d.normalizer_nonneg _ _) zero_le_one

#print axioms normalizer_le

def firstCap (h : Bool) : ℕ := if h then 1001114 else 1002907
def fullCap (h : Bool) : ℕ := if h then 102383 else 103935

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem first_cap (h : Bool) : gammaN h 10 * 1000000 ≤ firstCap h * G := by
  cases h <;> decide +kernel

theorem product_full (h : Bool) (d : Schedule)
    (step : ∀ i : Fin 32, d.gamma (i.val+10) ≤ (gammaN h (i.val+10) : ℝ) / G) :
    d.normalizer 32 9 ≤ (fullCap h : ℝ) / 100000 := by
  have h10 : d.gamma 10 ≤ (firstCap h : ℝ)/1000000 := by
    refine (step 0).trans ?_
    rw [div_le_div_iff₀ (by norm_num [G]) (by norm_num)]
    exact_mod_cast first_cap h
  have rest := normalizer_rest h d fun i => step i.succ
  rw [show 32 = 31+1 by rfl,d.normalizer_succ]
  refine (mul_le_mul h10 rest (d.normalizer_nonneg _ _) (by positivity)).trans ?_
  cases h <;> norm_num [firstCap,gammaCap,fullCap]

#print axioms product_full
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
