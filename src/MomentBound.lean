import MomentMean
namespace Short2755.Primary.RootGame.Moment
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (μ : Law I) (b : ℚ) (x : J → I → ℚ)

theorem bound (hb : 0 < b) (nn : ∀ j i, 0 ≤ x j i) (w : Row)
    (law : Counts μ w x) (m : ℚ) (hm : both w id ≤ m)
    (joint : pairs μ (lit b x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit b x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (h : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i) :
    μ.ev mx ≤ Alt131.c + (both w (fee b) + z + shift b m)/2^127 + μ.ev other := by
  obtain ⟨lo, hi⟩ := clipped μ b x hb nn w law m hm
  have v := varianceBound μ (lit b x) _ _ lo hi le_rfl joint
  have est := majorize μ mx _ _ Alt131.c (b/2^127) _ (by positivity) hi (cover b x mx other z h)
  rw [RootGame.add, RootGame.add, RootGame.const] at est
  have charge : μ.ev (bill b x) ≤ both w (fee b) :=
    law (fee b) (by simp [fee,cut,min_eq_left (by positivity : (0:ℚ) ≤ 2*b)]) (fun _ _ => nonneg hb _)
  apply est.trans
  have q := div_le_div_of_nonneg_right (add_le_add_left v ((m/2^127-Alt131.c+b/2^127)^2))
    (by positivity : (0:ℚ) ≤ 4*(b/2^127))
  have e : ((m/2^127-Alt131.c+b/2^127)^2 + (m/2^127)^2/10^6)/(4*(b/2^127)) =
      shift b m/2^127 := by
    unfold shift base
    field_simp
    ring
  simp only [add_div] at q e ⊢
  linarith only [q, exactBill μ b x hb, charge, e]
#print axioms bound
end
end Short2755.Primary.RootGame.Moment
