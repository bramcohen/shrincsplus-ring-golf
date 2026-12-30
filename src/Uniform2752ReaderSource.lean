import Uniform2752ReaderAtoms
import Uniform2752ReaderTags

/-! Turn the source table and tape counts, together with a per-copy
terminal payment, into the source field of GridBounds. -/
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

def gameAt (b : T.B) :=
  (z (some b)).selected (F (T.tagKey b)) (hu _ (T.tag_live b))

def optionsAt (b : T.B) :=
  decodeLaw (decoderP point2752 (z (some b)).input (F (T.tagKey b)))

theorem source_counts (tag : PairGrid Ω → Option T.B)
    (obs : PairGrid Ω → ReaderAtom (Q-2)) (pay : PairValues Ω)
    (idle : ∀ i, tag i = none → pay i.1 i.2.1 i.2.2 = 0)
    (active : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Calm ∧
      ∀ i, tag i = some b →
        castQ (pay i.1 i.2.1 i.2.2) ≤ s.bill (gameAt F T Q z hu b) (obs i))
    (count : ∀ b y,
      castQ ((((univ.filter fun i => tag i = some b).filter fun i => obs i = y).card : ℚ) /
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) ≤
      castQ (T.w b) * Pr[= y | atomLaw (Q-2) (gameAt F T Q z hu b) (optionsAt F T Q z b)]) :
    castQ (gridMean pay) ≤ ∑ b, castQ (T.w b) * restAt F T Q z hu b := by
  refine payment_grid tag pay (fun b => castQ (T.w b)) (restAt F T Q z hu) idle ?_
  intro b
  obtain ⟨s, hs, calm, localPay⟩ := active b
  let g := gameAt F T Q z hu b
  let dd := optionsAt F T Q z b
  have pos : (0:ℚ) < (Fintype.card Ω : ℚ) * (2^128 * 2^128) := by
    have h : 0 < Fintype.card Ω := Fintype.card_pos
    positivity
  have bound := atom_payment (univ.filter fun i => tag i = some b) obs
    (fun i => pay i.1 i.2.1 i.2.2) _ pos (castQ (T.w b)) (atomLaw (Q-2) g dd)
    (s.bill g) (count b) (fun i hi => localPay i (mem_filter.mp hi).2)
  rw [s.bill_mean g dd calm] at bound
  simp only [restAt, hs]
  exact bound

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
