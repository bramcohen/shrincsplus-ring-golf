import Uniform2752ReaderLogAssembly
import Uniform2752ReaderWalkPrice
import Uniform2752ReaderPanels

/-! Price the same failure-log slots by the short physical walk. The
tag inputs depend on the common signature size. Every program handed
to the service or tested for coverage is the failure-log program. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)


open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame

section
variable {K Z Ω I : Type} [Fintype Z] [DecidableEq K] [Fintype Ω] [Nonempty Ω]
    (F : K → Failures) (T : Tags K Z) (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (Q : ℕ) (P : T.B → PhysicalTag SignerLog.sub.sizes I) (b₀ : T.B)
    (hu : ∀ k, T.live k → usable (F k))
    (key : PairGrid Ω → K) (Us : Ω → Prop)
    (fee : PairValues Ω) (η : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (tag : PairGrid Ω → Option T.B) (obs : PairGrid Ω → ReaderAtom (Q-2))

theorem walk_price (hq : 4 ≤ Q-2)
    (factor : ∀ i, usable (F (key i)) ↔ Us i.1)
    (off : ∀ ω l r, ¬ Us ω → fee ω l r + ind (η ω l r) = 0)
    (present : ∀ i : PairGrid Ω, Us i.1 → tag i ≠ none)
    (proposal : T.B → Proposal (enlarged SignerLog.sub.sizes) I)
    (cls : ∀ b, (P b).cls = fun _ => proposal b)
    (checks : ∀ b, ∀ i : PairGrid Ω, Us i.1 → tag i = some b →
      (P b).WalkTest (machinePrograms SignerLog.sub) a
        (gameAt F T Q (slots T a Q P b₀) hu b) (obs i) (proposal b)
        (η i.1 i.2.1 i.2.2) (fee i.1 i.2.1 i.2.2))
    (count : ∀ k, usable (F k) → ∀ b y,
      let ids := univ.filter (fun i => key i = k)
      (((ids.filter fun i => tag i = some b).filter fun i => obs i = y).card : ℝ≥0∞) ≤
      (ids.card : ℝ≥0∞) * castQ ((T.xi k).wt (some b)) *
        Pr[= y | atomLaw (Q-2) (gameAt F T Q (slots T a Q P b₀) hu b)
          (optionsAt F T Q (slots T a Q P b₀) b)]) (k : K) :
    let ids := univ.filter (fun i => key i = k)
    (∑ i ∈ ids, castQ (addLaunch Us (fun ω l r => fee ω l r + ind (η ω l r))
      i.1 i.2.1 i.2.2)) ≤ (ids.card : ℝ≥0∞) *
        T.amount (fun k => usable (F k)) (tagValue F T Q (slots T a Q P b₀) hu) k := by
  refine price_from_counts F T Q (slots T a Q P b₀) hu key Us fee η tag obs
    hq factor off present ?_ ?count k
  case count => exact count
  intro b
  let pg := machinePrograms SignerLog.sub
  refine ⟨(P b).tag pg a (Q-2), rfl, ?_, (P b).calm pg a, ?_⟩
  · obtain ⟨s, e, h⟩ := (P b).paid pg a (Q-2)
    change some ((P b).tag pg a (Q-2)) = some s at e
    rw [Option.some.inj e]
    exact h
  intro i h hit
  obtain ⟨⟨link, saved, once⟩, cost, event⟩ := checks b i h hit
  exact (P b).covers pg a (gameAt F T Q (slots T a Q P b₀) hu b) (obs i) (proposal b) hq (cls b)
    link saved once (η i.1 i.2.1 i.2.2) (fee i.1 i.2.1 i.2.2) cost event

end

variable {Z : Type} [Fintype Z] (D : Finset ShrincsGolf.Query)
    (T : Tags (RawTable × Experiment.Seed D) Z) (leaf : T.B → ReaderLeaf)

def panels (b : T.B) : PhysicalTag SignerLog.sub.sizes Empty := (leaf b).physical

theorem panels_cls (b : T.B) :
    (panels D T leaf b).cls = fun _ => seedBid (leaf b).desk.quote := rfl

theorem panels_grant (b : T.B) :
    (panels D T leaf b).panel.grant = fun _ _ _ => false := rfl

theorem panels_service (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ) (b₀ b : T.B) :
    ∃ s, (slots T a Q (panels D T leaf) b₀ (some b)).service = some s ∧ s.Four ∧ s.Calm := by
  let p := panels D T leaf b
  let pg := machinePrograms SignerLog.sub
  refine ⟨p.tag pg a (Q-2), rfl, ?_, p.calm pg a⟩
  obtain ⟨s, e, h⟩ := p.paid pg a (Q-2)
  change some (p.tag pg a (Q-2)) = some s at e
  rw [Option.some.inj e]
  exact h

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
