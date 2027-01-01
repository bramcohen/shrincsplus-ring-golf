import ReaderMeasurePadding2752

/-! Stability reduces to a check on the original source coordinates.
See ReaderMeasureSpace2752, Completing the partial source placement. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients

theorem Pairing.complete_eq {A J : Type} {U N M : Finset Query}
    {f g : A → Option Query} {hf : Pairing.Single f} {hg : Pairing.Single g}
    (e : f = g) (d : N = M) :
    Pairing.complete (J := J) U N f hf = Pairing.complete U M g hg := by
  subst g M
  rfl

namespace Direct.Placement
variable {D : Finset Query} {coin : Draw} {J V : Type} [Fintype J]
    {m : Direct D coin J V} (p : Placement m)

def link (i : m.pad.Index) : Pairing (↥D ⊕ (J ⊕ ↥(m.pool))) :=
  Pairing.complete m.pool (m.book.space.cells (m.drop i))
    (p.send (m.drop i)) (p.single (m.drop i))

def written (i : m.pad.Index) (f : Query → Ans) :=
  (p.link i).write (m.pad.words i) f

theorem drop_refill (i : m.pad.Index) (f : Query → Ans) :
    m.drop (m.pad.refill i (p.written i f)) =
      m.edit (m.drop i) (fun d => p.written i f (.inl d)) := rfl

theorem fixed (i : m.pad.Index) (f : Query → Ans) :
    p.link (m.pad.refill i (p.written i f)) = p.link i := by
  have h := p.stable (m.drop i) (fun d => p.written i f (.inl d))
    (fun d hd => (p.link i).untouched (m.pad.words i) f (a := .inl d) hd)
  unfold link
  rw [p.drop_refill]
  exact Pairing.complete_eq h.1 h.2

def routes : Routes m.pad where
  link := p.link
  domain i := Pairing.covers J m.pool _ _ (p.single (m.drop i))
    (m.bound (m.drop i)) (p.inside (m.drop i))
  stable := p.fixed

#print axioms drop_refill
#print axioms fixed
#print axioms routes
end Direct.Placement
#print axioms Pairing.complete_eq
end
end Uniform2752.Reader.Prep.Measure
