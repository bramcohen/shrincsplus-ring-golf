import RootGamePositions
import RootInactivePool
namespace Short2755.Primary.RootGame
open Windows Coverage Credit RateAudit Finset Shared
open Grid.Join.CoverageSplit.RootInactive (both pooled heavy light2)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def litAt (x : J → I → ℚ) (j : J) (i : I) := clip (x j i) / 2^127
def paidAt (x : J → I → ℚ) (z : ℚ) (other : I → ℚ) (i : I) :=
  (∑ j, heavy (x j i))/2^127 + z/2^127 + other i

-- This compares unconditioned sums across positions. A zero entry can pad a
-- missing position. The comparison is only used on three functions vanishing at zero.
def Counts (μ : Law I) (w : Row) (x : J → I → ℚ) :=
  ∀ g : ℚ → ℚ, g 0 = 0 → (∀ v, 0 ≤ v → 0 ≤ g v) →
    μ.ev (fun i => ∑ j, g (x j i)) ≤ both w g

theorem normalized (x : ℚ) : acc*(x/scale) = x/2^127 := by
  have ha : 0 < acc := by decide +kernel
  unfold scale
  field_simp

theorem subtraction (w : Row) :
    both w id - both w heavy = both w clip := by
  unfold both Grid.Join.CoverageSplit.Ledger.total Grid.Join.CoverageSplit.RootInactive.amount
  have submean {A : Type} [Fintype A] (f g : A → ℚ) :
      ShrincsGolfCandidate.CodeW.umean A (fun i => f i - g i) =
      ShrincsGolfCandidate.CodeW.umean A f - ShrincsGolfCandidate.CodeW.umean A g := by
    simp only [ShrincsGolfCandidate.CodeW.umean,sum_sub_distrib,sub_div]
  simp only [heavy,id_eq,submean,mul_sub,sum_sub_distrib]
  ring

theorem pooledMoments (t : Tape I) (w : Row) (x : J → I → ℚ) (z : ℚ)
    (hz : 0 ≤ z) (other : I → ℚ)
    (hx : ∀ j i, 0 ≤ x j i) (law : Counts t.toLaw w x)
    (cover : ∀ i, t.mx i ≤ max Alt131.c (sumAt (litAt x) i) + paidAt x z other i)
    (pair : pairs t.toLaw (litAt x) ≤ (1+1/10^6)*(t.ev (sumAt (litAt x)))^2)
    (high : t.ev other ≤ acc*Cap.U w + Cap.F w) :
    Moments t (pooled w z) (sumAt (litAt x)) (paidAt x z other) := by
  have h := (repricing .equal).1
  have hc : clip 0 = 0 := min_eq_left (by positivity)
  have nn (v : ℚ) (hv : 0 ≤ v) : 0 ≤ clip v := le_min hv (by positivity)
  have he (v : ℚ) (_ : 0 ≤ v) : 0 ≤ heavy v := sub_nonneg.mpr (min_le_left _ _)
  have hp := scale_pos
  refine moments (litAt x) t (pooled w z) (paidAt x z other) ?_ ?_ cover ?_ ?_ ?_ pair ?_
  · exact div_nonneg (add_nonneg (Grid.Join.CoverageSplit.RootInactive.nn w fun _ h => h) hz) hp.le
  · exact div_nonneg (add_nonneg (Grid.Join.CoverageSplit.RootInactive.nn w he) hz) hp.le
  · apply sum_nonneg
    intro i _
    exact mul_nonneg (t.pos i) (sum_nonneg fun j _ => div_nonneg (nn _ (hx j i)) (by norm_num))
  · change t.ev (fun i => ∑ j, clip (x j i) / 2^127) ≤
      acc*((both w id + z)/scale - (both w heavy + z)/scale)
    simp only [←sum_div,div,←sub_div,add_sub_add_right_eq_sub,normalized,subtraction]
    exact div_le_div_of_nonneg_right (law clip hc nn) (by norm_num)
  · have a := law light2 (by simp [light2,hc]) (fun _ _ => sq_nonneg _)
    have e : acc^2*(pooled w z).off = both w light2 / (2^127)^2 := by
      change acc^2*(both w light2 / scale^2) = _
      have ha : 0 < acc := by decide +kernel
      unfold scale
      field_simp
    rw [e]
    unfold diagonal litAt
    simp only [div_pow,div,←sum_div,←interchange]
    exact div_le_div_of_nonneg_right a (by norm_num)
  · unfold paidAt extras pooled
    rw [add,add,div,const,normalized,add_div]
    have eh := law heavy (by simp [heavy,hc]) he
    linarith only [high,div_le_div_of_nonneg_right eh (by norm_num : (0:ℚ) ≤ 2^127)]
#print axioms pooledMoments
end
end Short2755.Primary.RootGame
