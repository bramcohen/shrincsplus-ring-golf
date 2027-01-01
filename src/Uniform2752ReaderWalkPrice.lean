import Uniform2752ReaderPhysical
import Uniform2752ReaderCounts
import Uniform2752ReaderCoverage

/-! Check the full replica price with the same physical panels as
physicalReader. All witnesses refer to the short walk at the observed
starts, options and original tape of each supported copy. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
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
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.Contest (machinePrograms)
open Strong2754.Physical (decoderP)
open ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)
attribute [local irreducible] frame

namespace PhysicalTag
variable {sz : ShrincsGolf.Sizes} {I : Type} {q : ℕ}
    (p : PhysicalTag sz I) (pg : _root_.Alias29.Contest.Programs sz)
    (adv : ShrincsGolf.Adversary sz) (g : Game _root_.Alias29.U2754.Digest.Answer)
    (u : ReaderAtom q) (c : Proposal (enlarged sz) I)

def WalkTest (η : Prop) (T : ℚ) : Prop :=
  let k := p.usesAt pg adv g u c
  let bid := p.offerAt pg adv g u c
  (∃ link : ∀ i, Fin (k i - 1) → ℕ,
    (∀ i < q-4, ∀ t, link i t < i ∧ k (link i t) = 0) ∧
    (∀ i < q-4, ∀ j < q-4, ∀ t v, link i t = link j v → i = j ∧ t.val = v.val)) ∧
  T ≤ (∑ i, (bid i).rate.fee) ∧
  (η → signal g ((p.tag pg adv q).terminalCore g u) ∨
    ∃ i : Fin (q-4), ((univ.filter (bid i).target).card : ℚ) ≤
      2^256 * physicalCap (bid i).row ∧ (bid i).target (u.2.2 (Suffix.idx i)))

end PhysicalTag

variable {K Z Ω I : Type} [Fintype Z] [DecidableEq K] [Fintype Ω] [Nonempty Ω]
    (F : K → Failures) (T : Tags K Z) (a : ShrincsGolf.Adversary images2752.sizes)
    (Q : ℕ) (P : T.B → PhysicalTag images2752.sizes I) (b₀ : T.B)
    (hu : ∀ k, T.live k → usable (F k))
    (key : PairGrid Ω → K) (Us : Ω → Prop)
    (fee : PairValues Ω) (η : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (tag : PairGrid Ω → Option T.B) (obs : PairGrid Ω → ReaderAtom (Q-2))

theorem walk_price (hq : 4 ≤ Q-2)
    (factor : ∀ i, usable (F (key i)) ↔ Us i.1)
    (off : ∀ ω l r, ¬ Us ω → fee ω l r + ind (η ω l r) = 0)
    (present : ∀ i : PairGrid Ω, Us i.1 → tag i ≠ none)
    (proposal : T.B → Proposal (enlarged images2752.sizes) I)
    (cls : ∀ b, (P b).cls = fun _ => proposal b)
    (checks : ∀ b, ∀ i : PairGrid Ω, Us i.1 → tag i = some b →
      (P b).WalkTest (machinePrograms images2752) a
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
  let pg := machinePrograms images2752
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
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
