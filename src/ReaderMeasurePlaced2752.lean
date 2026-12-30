import ReaderMeasureCompletion2752
import ReaderMeasureKept2752

/-! The common law from the original partial placement. ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Direct.Placement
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

variable {D : Finset Query} {coin : Draw} {J V : Type} [Fintype J]
    {m : Direct D coin J V} (p : Placement m) (n : ℕ)

theorem answer (b : m.pad.book.space.Leaf n) (d : D) (q : Query)
    (h : p.send (m.drop b.1) d = some q) :
    ((p.routes.projection n).key b).2.2 d = m.pad.book.table n b q :=
  p.routes.matched n b d q h

variable (hb : Bank.book ⊆ D) (C : Calls D) (R : MachineState → ℕ → Prop)
    (entry : P → Fin (newCT 0) → MachineState)
    (ok : ∀ i : m.Index, Kept hb C R entry (fun d => p.send i d = none) i.1.2.2)
include ok

theorem rows :
    LocalRows hb (Owner.normalized R entry C) coin (fullTree D coin)
      m.pad.book n p.routes.copies :=
  Routes.local_rows hb C R entry p.routes n (fun i => ok (m.drop i))

theorem law :
    let s := m.pad.book.space
    let L := p.routes.projection n
    let A := Owner.normalized R entry C
    L.Represents (avgKeys nu (Experiment.original D)) ∧
    (∀ e j, (∑ b : s.Leaf n, if s.exterior n b = e ∧ s.column n b = j
      then s.wt n b else 0) = s.marginal n e / 2^256) ∧
    (∀ b : s.Leaf n, failure hb A (L.key b) =
      exteriorMask hb A coin (fullTree D coin) m.pad.book n (s.exterior n b)) ∧
    (∀ (F : s.Fine → Prop) (N : Finset Query), (∀ i, F i → s.cells i = N) →
      ∀ (w : Words N) (d : Tape n),
        (∑ b : s.Leaf n, if F b.1 ∧ s.assignment n b = ⟨N,(w,d)⟩
          then s.wt n b else 0) =
        (∑ b : s.Leaf n, if F b.1 then s.wt n b else 0) / (2^256 : ℚ)^(N.card+n)) :=
  joint hb (Owner.normalized R entry C) coin (fullTree D coin) m.pad.book n p.routes.copies
    (p.rows n hb C R entry ok)

#print axioms answer
#print axioms rows
#print axioms law
end
end Uniform2752.Reader.Prep.Measure.Direct.Placement
