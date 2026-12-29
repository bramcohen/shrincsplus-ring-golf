import Uniform2752ReaderSource
import Uniform2752ReaderFibre

/-! Per-key test for the full source price. The absent tag contributes
nothing at a usable key. For a live tag each observed triple includes
the fair tape, including the four launch cells. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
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

theorem key_price {A : Type} (k : K) (ids : Finset A) (tag : A → Option T.B)
    (obs : A → ReaderAtom (Q-2)) (charge : A → ℝ≥0∞)
    (hq : 4 ≤ Q-2)
    (idle : ¬ usable (F k) → ∀ i ∈ ids, charge i ≤ 1)
    (live : usable (F k) → ∀ i ∈ ids, tag i ≠ none)
    (active : usable (F k) → ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four ∧ s.Calm ∧
      ∀ i ∈ ids, tag i = some b →
        charge i ≤ castQ (4*floorQ) + s.bill (gameAt F T Q z hu b) (obs i))
    (count : usable (F k) → ∀ b y,
      (((ids.filter fun i => tag i = some b).filter fun i => obs i = y).card : ℝ≥0∞) ≤
      (ids.card : ℝ≥0∞) * castQ ((T.xi k).wt (some b)) *
        Pr[= y | atomLaw (Q-2) (gameAt F T Q z hu b) (optionsAt F T Q z b)]) :
    ∑ i ∈ ids, charge i ≤ (ids.card : ℝ≥0∞) *
      T.amount (fun k => usable (F k)) (tagValue F T Q z hu) k := by
  refine fibre_price ids charge F T k tag _ idle live ?_
  intro h b
  obtain ⟨s, hs, four, calm, localPay⟩ := active h b
  let g := gameAt F T Q z hu b
  let dd := optionsAt F T Q z b
  have eq : tagValue F T Q z hu b = castQ (4*floorQ) + s.rest g dd := by
    simp only [tagValue, Slot.chargeAt, hs]
    exact s.value_split hq four g dd
  have bound := fibre_bill (ids.filter fun i => tag i = some b) obs charge
    (atomLaw (Q-2) g dd) (fun y => castQ (4*floorQ) + s.bill g y)
    ((ids.card : ℝ≥0∞) * castQ ((T.xi k).wt (some b))) (count h b)
    (fun i hi => localPay i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  rw [expectedValue_add, ev_const, s.bill_mean g dd calm, mul_assoc] at bound
  rw [eq]
  exact bound

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
