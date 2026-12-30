import ReaderMeasureRoutes2752
import ReaderMeasureJoint2752

/-! Read the projected source at a matched or an untouched coordinate.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Direct.Routes
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Alias29.U2752.Coupled (fillFree)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients

variable {D : Finset Query} {coin : Draw} {J V : Type} [Fintype J]
    {m : Direct D coin J V} (r : Routes m) (n : ℕ)

abbrev projection := projected coin (fullTree D coin) m.book n r.copies

theorem same_key (b : m.book.space.Leaf n) :
    ((r.projection n).key b).2.1 = ((m.book.atIndex b.1).gate b.1.2.1 b.2.1).sk := rfl

theorem same_raw (b : m.book.space.Leaf n) :
    ((r.projection n).key b).1 = b.1.1.1.1 := rfl

theorem matched (b : m.book.space.Leaf n) (d : D) (q : Query)
    (h : (r.link b.1).send (.inl d) = some q) :
    ((r.projection n).key b).2.2 d = m.book.table n b q := by
  have hq : q ∈ m.book.space.cells b.1 := (r.domain _ _).mpr (by
    rw [((r.link b.1).inverse _ _).mp h] <;> rfl)
  change (r.link b.1).write (m.words b.1) (fillFree (r.old b.1) b.2.1) (.inl d) = _
  simp only [(r.link b.1).hit _ _ h,Book.table,fillFree,dif_pos hq]

theorem untouched (b : m.book.space.Leaf n) (d : D)
    (h : (r.link b.1).send (.inl d) = none) :
    ((r.projection n).key b).2.2 d = b.1.1.2.2 d :=
  (r.link b.1).untouched (m.words b.1) (fillFree (r.old b.1) b.2.1) h

#print axioms same_key
#print axioms same_raw
#print axioms matched
#print axioms untouched
end
end Uniform2752.Reader.Prep.Measure.Direct.Routes
