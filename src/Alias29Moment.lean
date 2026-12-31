import Alias29Budget
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (μ : Law I) (b : ℚ) (x : J → I → ℚ)
theorem measured (hb : 0 < b) (nn : ∀ j i, 0 ≤ x j i) (m : ℚ)
  (hm : μ.ev (sumAt x) ≤ m)
  (joint : pairs μ (lit b x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit b x)))^2)
  (mx other : I → ℚ) (z : ℚ)
  (h : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i) :
  μ.ev mx ≤ Alt131.c + (μ.ev (bill b x) + z + shift b m)/2^127 + μ.ev other := by
 have lo : 0 ≤ μ.ev (sumAt (lit b x)) := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (μ.pos i)
   (sum_nonneg fun j _ => div_nonneg (le_min (nn j i) (by positivity)) (by norm_num))
 have hi : μ.ev (sumAt (lit b x)) ≤ m/2^127 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right hm (by norm_num : (0:ℚ) ≤ 2^127))
  rw [←RootGame.div]
  apply RootGame.mono
  intro i
  simp only [sumAt,Moment.lit,←sum_div]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => min_le_left _ _) (by norm_num)
 have v := varianceBound μ (lit b x) _ _ lo hi le_rfl joint
 have est := majorize μ mx _ _ Alt131.c (b/2^127) _ (by positivity) hi (cover b x mx other z h)
 rw [RootGame.add, RootGame.add, RootGame.const] at est
 apply est.trans
 have q := div_le_div_of_nonneg_right (add_le_add_left v ((m/2^127-Alt131.c+b/2^127)^2))
  (by positivity : (0:ℚ) ≤ 4*(b/2^127))
 have e : ((m/2^127-Alt131.c+b/2^127)^2 + (m/2^127)^2/10^6)/(4*(b/2^127)) =
   shift b m/2^127 := by
  unfold Moment.shift base
  field_simp
  ring
 simp only [add_div] at q e ⊢
 linarith only [q, exactBill μ b x hb, e]
#print axioms measured
end
end Short2755.Primary.RootGame.Alias29
