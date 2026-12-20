import Uniform2754HighSourceOrderedEventOrdForestGammaCheck
import Uniform2754HighSourceOrderedEventOrdGasInduction

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
noncomputable section
set_option maxHeartbeats 1200000

open RunChain Finset

theorem normalizer_le (h : Bool) (d : Schedule)
    (first : d.gamma 10 ≤ 1)
    (step : ∀ i : Fin 31, d.gamma (i.val+11) ≤ (gammaN h (i.val+11) : ℝ) / G) :
    d.normalizer 32 9 ≤ (gammaCap h : ℝ) / 100000 := by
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
  rw [show 32 = 31+1 by rfl,d.normalizer_succ]
  refine (mul_le_mul first (aux 31 le_rfl) (d.normalizer_nonneg _ _) zero_le_one).trans ?_
  rw [one_mul,div_le_div_iff₀ (by norm_num [G]) (by norm_num)]
  exact_mod_cast gammaProd_bound h

#print axioms normalizer_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
