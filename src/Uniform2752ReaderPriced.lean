import Uniform2752ReaderPopulation
import Uniform2752ReaderGrid

/-! The source test of GridBounds follows from the price of the entire
population under the R8 source law. Only finite constants are cancelled. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open _root_.Uniform2752.Reader.Prep

private theorem cancel_const {a b : ℝ≥0∞} {r : ℚ}
    (h : castQ r + a ≤ castQ r + b) : a ≤ b := by
  have finite : castQ r ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases Classical.em (b = ⊤) with hb | hb
  · rw [hb]; exact le_top
  have right := ENNReal.add_ne_top.mpr ⟨finite, hb⟩
  have ha := (ENNReal.add_ne_top.mp (ne_top_of_le_ne_top right h)).2
  have ht := ENNReal.toReal_mono right h
  rw [ENNReal.toReal_add finite ha, ENNReal.toReal_add finite hb] at ht
  exact (ENNReal.toReal_le_toReal ha hb).mp (le_of_add_le_add_left ht)

variable {K Z Ω : Type} [Fintype Z] [DecidableEq K] [Fintype Ω] [Nonempty Ω]
    {keys : ProbComp K} (F : K → Failures) (T : Tags K Z) (Q : ℕ)
    (z : Option T.B → Slot (Q-2)) (hu : ∀ k, T.live k → usable (F k))

theorem priced_source (rep : T.Represents keys)
    (full : ∀ k, usable (F k) → 0 < T.mass k → T.live k) (law : Laws keys F)
    (low : 380724 ≤ Q) (paid : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four)
    (Us : Ω → Prop) (y : PairValues Ω) (nn : ∀ ω a b, 0 ≤ y ω a b)
    (count : (Fintype.card {ω // ¬ Us ω} : ℚ) = lostMass F T * Fintype.card Ω)
    (price : castQ (gridMean (addLaunch Us y)) ≤
      expectedValue keys (T.amount (fun k => usable (F k)) (tagValue F T Q z hu))) :
    castQ (gridMean y) ≤ ∑ b, castQ (T.w b) * restAt F T Q z hu b := by
  rw [← launch_source Us y _ count (lost_nn F T) (lost_small F T rep law) nn,
    source_average F T Q z rep hu full (by omega) paid, common] at price
  rw [add_comm _ (castQ (credit (lostMass F T))),
    add_comm (castQ (lostMass F T) + ∑ b, castQ (T.w b) * restAt F T Q z hu b)] at price
  exact cancel_const (cancel_const price)

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
