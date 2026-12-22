import Uniform2754WarmReplayRoute
import Uniform2754WarmReplayGrid
import Uniform2754RimArithmeticScaleAdaptiveRadius
import Uniform2754RimArithmeticEndExact78

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 8192

theorem answer_eq (A : ℕ) (T : Moments) (L : Routes) (c h : ℕ) :
    answer A T L c h = Adaptive.run 28 A L T c h := by
  simp only [answer,Adaptive.run,Adaptive.piece_message,Adaptive.row_eq]

private def rescale := (List.range 6).all fun c => (List.range (29-c)).all fun h =>
  decide ((1020*32400^2 : ℤ)^50 * WarmGrid.target c h = (get (lookup candidate78 c) h : ℤ))

theorem rescaled (c h : ℕ) (hc : c < 6) (hh : c+h ≤ 28) :
    (1020*32400^2 : ℤ)^50 * WarmGrid.target c h = (get (lookup candidate78 c) h : ℤ) := by
  have ok : rescale = true := by decide +kernel
  simp only [rescale,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  exact ok c hc h (by omega)

/-- The premise of the warm price conversion follows from the midpoint
certificate, the signed support and the six packed early rows. -/
theorem replay {B m : ℤ} (hB : 1 ≤ B) (L : Routes)
    (cover : Adaptive.Covers [9,8,7,6] (0,0) L)
    (active : L.all (fun z => Adaptive.charged z.2) = true)
    (middle : Adaptive.needs 28 (Cap.later 28) WarmGrid.midpoint)
    (bound : ∀ c, c < 6 → mass 179 WarmGrid.midpoint L c + m < B)
    (checks : ∀ c h, c < 6 → c+h ≤ 28 →
      compareDigit B (28+29*h)
        (packedSum B 179 WarmGrid.midpoint L c % B^(29*(29-c)))
        (total h * WarmGrid.target c h) m = true)
    (c h : ℕ) (hc : c < 6) (hh : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  have e := verify hB 179 WarmGrid.midpoint L c h hh (WarmGrid.target c h) m
    (bound c hc) (checks c h hc hh)
  rw [answer_eq,←Adaptive.run_radius 28 L _ _ active middle c h hh] at e
  unfold Adaptive.run at e
  rw [Adaptive.plain_eq 28 _ _ _ _ _ cover (Cap.later_swap 28 (by decide)) c h hh] at e
  rw [Cap.numerator_eq 28 c h hh (by decide),←rescaled c h hc hh]
  change (1020*32400^2 : ℤ)^50 * Cap.block 28 [9,8,7,6] 179 (Cap.later 28) (0,0) c h = _
  rw [e]

#print axioms replay
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
