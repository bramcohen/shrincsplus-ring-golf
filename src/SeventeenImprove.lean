import SeventeenCap
namespace Short2755.Primary.RootGame.Seventeen
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open _root_.Short2755.Primary.Grid.Join.Measure
open Gain
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
variable {w : Row} {x : J → I → ℚ}

theorem improve {q : ℕ} {a : Trial I q} {p z : ℚ}
    {L : Distinct.Layout J K} {other b : I → ℚ}
    (hw : w ∈ tightTable) (hz : 0 ≤ z)
    (num : both w id + z ≤ RootInactive.room w)
    (m fee fraction : ℚ) (pay : both w price + z ≤ fee)
    (sum : (cutoff+2)*fee + fraction*(w.second*scale^2) ≤ m*scale^2)
    (t : Inputs L a p w z x other b)
    (tight : both w spill + 251/1000 + a.tape.ev b ≤ fraction*(w.second*scale^2)) :
    a.tape.ev (fun i => (a.earlyScore i)^2) ≤ m := by
  have law := t.law
  have hp := law price (by simp [price,clip,min_eq_left (show (0:ℚ) ≤ 2*d .equal by decide +kernel)])
    (fun v _ => add_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (div_nonneg (sq_nonneg _) (by have := (repricing .equal).1; positivity)))
  have hs := law spill (by simp [spill]) (fun v hv => mul_nonneg hv (le_max_left _ _))
  have h := mono a.tape.toLaw (f:=fun i => ∑ j, (x j i)^2)
    (g:=fun i => (cutoff+2)*(∑ j, price (x j i)) + ∑ j, spill (x j i)) (by
      intro i
      rw [mul_sum,←sum_add_distrib]
      exact sum_le_sum fun j _ => byPrice _ (t.nn j i))
  rw [add,mul,interchange] at h
  have diag := h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hp.trans ((le_add_of_nonneg_right hz).trans pay)) (by unfold cutoff; positivity)) hs)
  have u : a.tape.ev (sumAt x) ≤ 1/2 := (law id rfl (fun _ h => h)).trans
    (((le_add_of_nonneg_right hz).trans num).trans (smallMean w hw))
  have u0 : 0 ≤ a.tape.ev (sumAt x) := sum_nonneg fun i _ =>
    mul_nonneg (a.tape.pos i) (sum_nonneg fun j _ => t.nn j i)
  have pair : pairs a.tape.toLaw x ≤ 251/1000 := by
    linarith only [t.raw.bound hw,pow_le_pow_left₀ u0 u 2]
  have r := mono a.tape.toLaw t.comparison
  simp only [fun i => mul_comm ((a.earlyScore i)^2) (scale^2),add,mul] at r
  rw [square] at r
  unfold diagonal at r
  apply le_of_mul_le_mul_left _ (show 0 < scale^2 by have := scale_pos; positivity)
  linarith only [diag,r,tight,pair,sum]

#print axioms improve
end
end Short2755.Primary.RootGame.Seventeen
