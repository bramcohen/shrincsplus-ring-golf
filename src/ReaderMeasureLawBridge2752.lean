import ReaderMeasureLaw2752
import ReaderMeasureCount2752
import ReaderMeasureDestination2752

/-! # Wiring `ReaderMeasureLaw.law` and `rows` (`4.3.3`) into the `4.7.2` population interface

Connects `Factory.rows` and `Factory.law` (`ReaderMeasureLaw2752`, `4.3.3`) directly to
`ReaderMeasureCount2752.{discarded, prepared}` and `ReaderMeasureDestination2752.{on_cell,
physical_mean}` (`4.7.2`):
* `Factory.popgate_count`: derives `GridBounds.count` (`discarded`) on `f.direct.pad.book.space.Rows n`
  directly from `f.rows n`, together with `T.Represents`, `T.live → usable`, and `usable ∧ 0 < mass → T.live`.
* `Factory.popgate_law`: packages `Factory.popgate_count` together with `R4`, `CM` (column marginal
  `= marginal / 2^256`), exterior failure-mask invariance, and `FF` (free-word and suffix-tape
  uniformity `/ (2^256)^(N.card + n)`) from `f.law n`.
-/

namespace Uniform2752.Reader.Prep.Measure.Factory
open ShrincsGolf RiscvZkvm.Rv64 Alias29.Shortage Alias29.U2754.Images Finset
open Short2755.Primary.RootGame.FitsCert
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (lostMass)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Uniform2752.Reuse.Mask (avgKeys nu Experiment)
open Uniform2752.Reuse.Mask.LogRows (failure)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients

variable {D : Finset Query} {coin : Draw} {V : Type} (f : Factory D coin V) (n : ℕ)

/-- Wires `f.rows n` (`4.3.3`) into `ReaderMeasureCount2752.{discarded, prepared}` to discharge
`GridBounds.count` and tag representation for `4.7.2`. -/
theorem popgate_count
    (sel : (projected coin (fullTree D coin) f.direct.pad.book n f.placement.routes.copies).LiveLeaf
      (fun k => usable (failure f.policy.hb f.policy.norm k)) → Draw) :
    let B := f.direct.pad.book
    let c := f.placement.routes.copies
    let A := f.policy.norm
    let T := tags f.policy.hb A coin (fullTree D coin) B n c sel
    T.Represents (avgKeys nu (Experiment.original D)) ∧
    (∀ k, T.live k → usable (failure f.policy.hb A k)) ∧
    (∀ k, usable (failure f.policy.hb A k) → 0 < T.mass k → T.live k) ∧
    (Fintype.card {ω // ¬ active f.policy.hb A coin (fullTree D coin) B n ω} : ℚ) =
      lostMass (failure f.policy.hb A) T * Fintype.card (B.space.Rows n) := by
  have hp := prepared f.policy.hb f.policy.norm coin (fullTree D coin)
    f.direct.pad.book n f.placement.routes.copies sel
  have hd := discarded f.policy.hb f.policy.norm coin (fullTree D coin)
    f.direct.pad.book n f.placement.routes.copies sel (f.rows n)
  exact ⟨hp.1, hp.2.1, hp.2.2, hd⟩

/-- Wires both `f.rows n` and `f.law n` (`4.3.3`) into the `4.7.2` population interface:
tag representation, usability, `GridBounds.count`, column marginal (`CM`), exterior mask
invariance, and free-word/tape uniformity (`FF`). -/
theorem popgate_law
    (sel : (projected coin (fullTree D coin) f.direct.pad.book n f.placement.routes.copies).LiveLeaf
      (fun k => usable (failure f.policy.hb f.policy.norm k)) → Draw) :
    let B := f.direct.pad.book
    let s := B.space
    let c := f.placement.routes.copies
    let L := f.placement.routes.projection n
    let A := f.policy.norm
    let T := tags f.policy.hb A coin (fullTree D coin) B n c sel
    T.Represents (avgKeys nu (Experiment.original D)) ∧
    (∀ k, T.live k → usable (failure f.policy.hb A k)) ∧
    (Fintype.card {ω // ¬ active f.policy.hb A coin (fullTree D coin) B n ω} : ℚ) =
      lostMass (failure f.policy.hb A) T * Fintype.card (s.Rows n) ∧
    (∀ e j, (∑ b : s.Leaf n, if s.exterior n b = e ∧ s.column n b = j
      then s.wt n b else 0) = s.marginal n e / 2^256) ∧
    (∀ b : s.Leaf n, failure f.policy.hb A (L.key b) =
      exteriorMask f.policy.hb A coin (fullTree D coin) B n (s.exterior n b)) ∧
    (∀ (F : s.Fine → Prop) (N : Finset Query), (∀ i, F i → s.cells i = N) →
      ∀ (w : Words N) (d : Tape n),
        (∑ b : s.Leaf n, if F b.1 ∧ s.assignment n b = ⟨N, (w, d)⟩
          then s.wt n b else 0) =
        (∑ b : s.Leaf n, if F b.1 then s.wt n b else 0) / (2^256 : ℚ)^(N.card + n)) := by
  have hc := f.popgate_count n sel
  have hl := f.law n
  exact ⟨hc.1, hc.2.1, hc.2.2.2, hl.2.1, hl.2.2.1, hl.2.2.2⟩

#print axioms popgate_count
#print axioms popgate_law
end
end Uniform2752.Reader.Prep.Measure.Factory
