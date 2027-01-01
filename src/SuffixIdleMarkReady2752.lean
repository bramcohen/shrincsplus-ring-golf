import Uniform2752ReaderBill
import Uniform2752ReaderSource

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Strong2754.Physical (decoderP)
open _root_.Uniform2752.Reader.Prep

variable {K Z Ω : Type} [Fintype Z] [DecidableEq K] [Fintype Ω] [Nonempty Ω]
    (F : K → Failures) (T : Tags K Z) (Q : ℕ) (z : Option T.B → Slot (Q-2))
    (hu : ∀ k, T.live k → usable (F k))
    (tag : PairGrid Ω → Option T.B) (obs : PairGrid Ω → ReaderAtom (Q-2))
    (service : T.B → ServiceTag (Q-2))

private def sourceFee : PairValues Ω := fun ω a r =>
  let i : PairGrid Ω := (ω,a,r)
  match tag i with
  | none => 0
  | some b => (service b).rateSum (gameAt F T Q z hu b) (obs i)

private def sourceMark (ω : Ω) (a r : Fin (2^128)) : Prop :=
  let i : PairGrid Ω := (ω,a,r)
  match tag i with
  | none => False
  | some b => (service b).marked (gameAt F T Q z hu b) (obs i)

theorem _root_.Ready2752.SuffixIdleMark.checked
  (ω : Ω) (a r : Fin (2^128)) (h : tag (ω,a,r) = none) :
    ¬ sourceMark F T Q z hu tag obs service ω a r := by
  simp [sourceMark, h]

#print axioms _root_.Ready2752.SuffixIdleMark.checked
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
