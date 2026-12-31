import Uniform2752ReaderTags
import Uniform2752ReaderGridTop

/-! The two inputs to the reader top inequality on a paired population.
The transfer uses the retained indicator and the path uses the exact
same grid. Suffix fees and the signal-or-mark event occur only once. -/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep

variable {K Z : Type} [Fintype Z] [DecidableEq K]
    {keys : ProbComp K} (F : K → Failures) (T : Tags K Z)

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)

variable (Q : ℕ) (z : Option T.B → Slot (Q-2)) (hu : ∀ k, T.live k → usable (F k))
    {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- The three fields correspond to the unusable count, the source
marginal on the usable copies, and the player-path estimate. -/
structure GridBounds (Us : Ω → Prop) (X fee : PairValues Ω)
    (η : Ω → Fin (2^128) → Fin (2^128) → Prop) : Prop where
  count : (Fintype.card {ω // ¬ Us ω} : ℚ) = lostMass F T * Fintype.card Ω
  source : castQ (gridMean (fun ω a s => fee ω a s + ind (η ω a s))) ≤
    ∑ b, castQ (T.w b) * restAt F T Q z hu b
  path : (∑ ω, ∑ a, ∑ s, X ω a s) ≤
    (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
      (∑ ω, ∑ a, ∑ s, (fee ω a s + ind (η ω a s))) +
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) *
        (1/2^1500 + 3115008 * 2^40 * floorQ * lostMass F T) +
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * (Q-6 : ℕ) * floorQ^2)

theorem grid_path {Us : Ω → Prop} {X fee : PairValues Ω}
    {η : Ω → Fin (2^128) → Fin (2^128) → Prop} (b : GridBounds F T Q z hu Us X fee η) :
    castQ (gridMean X) ≤ common F T Q z hu + castQ (debit (Q-6) (lostMass F T)) :=
  (grid_normalize Us (Q-6) X fee η (lostMass F T) b.count b.path).trans
    (add_le_add (add_le_add le_rfl b.source) le_rfl)

theorem grid_top (rep : T.Represents keys)
    (full : ∀ k, usable (F k) → 0 < T.mass k → T.live k) (law : Laws keys F)
    (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (paid : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four)
    {Us : Ω → Prop} {X fee : PairValues Ω} {η : Ω → Fin (2^128) → Fin (2^128) → Prop}
    (b : GridBounds F T Q z hu Us X fee η) {actual : ℝ≥0∞}
    (transfer : actual ≤ castQ floorQ + castQ biasFactor * castQ (gridMean X)) :
    actual ≤ castQ biasFactor *
      expectedValue keys (T.amount (fun k => usable (F k)) (tagValue F T Q z hu)) :=
  prepared_top F T Q z rep hu full law low hi paid transfer (grid_path F T Q z hu b)

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
