import RootPrefixFull
import HighScaledReal
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open _root_.Short2755.Primary.Grid.Join.Measure
open Distinct ShrincsGolfCandidate.CodeW HighTail
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem highScaled (w : Row) (hw : w ∈ tightTable) (a : Bad)
    {c : ℚ} (hc : 1 ≤ c) (test : Scaled.checks c) (lim : c*(894/1000) ≤ 1) :
    (draw a).ev (fun j => single ((draw a).wt j)
      (fun n => hits (HighTail.excess (cls j)) n []) (2^40+w.cap) 0) ≤ Cap.U w := by
  have hl : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
  have hu : (weight a:ℚ) ≤ Z := by exact_mod_cast (liveMass a).2
  have nn : 0 ≤ Cap.U w := by
    have t := (Net.room w hw).1
    unfold Net.high at t
    have ha : 0 < acc := by decide +kernel
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left t (by positivity)) ha
  have b := (Scaled.combined w hw a).trans (Scaled.budget w hw)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ c)).trans ?_)
  · unfold HighTail.mix Law.ev
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    dsimp only
    rw [mul_left_comm c]
    by_cases mem : j ∈ live a
    · have e : (draw a).wt j = rate (weight a) (cls j) := if_pos mem
      rw [e,←Scaled.scaleSingle _ c]
      have safe := (control hl hu (cls j)).1
      exact mul_le_mul_of_nonneg_left (HighTail.monotone safe.lo (safe.hi.trans (by norm_num))
        (Scaled.sufficient hc test _) _ _) safe.lo
    · have e : (draw a).wt j = 0 := if_neg mem
      rw [e,zero_mul,zero_mul]
  · rw [←mul_assoc]
    exact mul_le_of_le_one_left nn lim


def endpoints (v u : ℚ) : Prop :=
  (Bands.checks v ∧ v*(323/1000)+u ≤ 1) ∨ (Scaled.checks v ∧ v*(894/1000)+u ≤ 1)

theorem completeEndpoints {K : Type} [Fintype K] (ν : Law K) (a : K → Bad)
    (w : Row) (hw : w ∈ tightTable) (num : RootInactive.both w id ≤ RootInactive.room w)
    {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u) (test : endpoints v u) (k : K) :
    average (a k) (2^40+w.cap) ≤ 1/2/scale := by
  rcases test with ⟨check,h⟩|⟨check,h⟩
  · exact complete ν a w hw num hv check ((le_add_of_nonneg_right hu).trans h) k
  · exact completeFrom ν a w hw num k
      (highScaled w hw (a k) hv check ((le_add_of_nonneg_right hu).trans h))
#print axioms completeEndpoints
end
end Short2755.Primary.RootGame.PrefixMean
