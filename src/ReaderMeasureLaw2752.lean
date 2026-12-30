import ReaderMeasureAccept2752

/-! R4, CM and FF from the single frozen-record producer.
See ReaderMeasureSpace2752, The physical producer. -/
namespace Uniform2752.Reader.Prep.Measure.Factory
open ShrincsGolf RiscvZkvm.Rv64 Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Short2755.Primary.RootGame.Alias29.External
open Uniform2752.Reuse.Mask
open Uniform2752.Reuse.Mask.LogRows
open Uniform2752.CountScreen (newCT)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients layoutDeep

variable {D : Finset Query} {coin : Draw} {V : Type} (f : Factory D coin V) (n : ℕ)

theorem rows :
    LocalRows f.policy.hb f.policy.norm coin (fullTree D coin)
      f.direct.pad.book n f.placement.routes.copies :=
  f.placement.rows n f.policy.hb f.policy.calls f.policy.retry f.policy.entry f.kept

theorem law :
    let s := f.direct.pad.book.space
    let L := f.placement.routes.projection n
    let A := f.policy.norm
    L.Represents (avgKeys nu (Experiment.original D)) ∧
    (∀ e j, (∑ b : s.Leaf n, if s.exterior n b = e ∧ s.column n b = j
      then s.wt n b else 0) = s.marginal n e / 2^256) ∧
    (∀ b : s.Leaf n, failure f.policy.hb A (L.key b) =
      exteriorMask f.policy.hb A coin (fullTree D coin) f.direct.pad.book n (s.exterior n b)) ∧
    (∀ (F : s.Fine → Prop) (N : Finset Query), (∀ i, F i → s.cells i = N) →
      ∀ (w : Words N) (d : Tape n),
        (∑ b : s.Leaf n, if F b.1 ∧ s.assignment n b = ⟨N,(w,d)⟩
          then s.wt n b else 0) =
        (∑ b : s.Leaf n, if F b.1 then s.wt n b else 0) / (2^256 : ℚ)^(N.card+n)) :=
  f.placement.law n f.policy.hb f.policy.calls f.policy.retry f.policy.entry f.kept

#print axioms rows
#print axioms law
end
end Uniform2752.Reader.Prep.Measure.Factory
