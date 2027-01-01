import ReaderMeasureDirect2752

/-! Exchange without an assumed product decomposition. ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Direct
open ShrincsGolf Alias29.Shortage
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 550
variable {D : Finset Query} {coin : Draw} {J V : Type} [Fintype J]

structure Routes (m : Direct D coin J V) where
  link : m.Index → Pairing (↥D ⊕ J)
  domain : ∀ i q, q ∈ m.book.space.cells i ↔ ((link i).slot q).isSome = true
  stable : ∀ i f, link (m.refill i ((link i).write (m.words i) f)) = link i

namespace Routes
variable {m : Direct D coin J V} (r : Routes m)

def put (i : m.Index) (f : Query → Ans) : m.Index :=
  m.refill i ((r.link i).write (m.words i) f)

def old (i : m.Index) := (r.link i).read (m.words i)

theorem back (i : m.Index) (f : Query → Ans) : r.put (r.put i f) (r.old i) = i := by
  unfold put old
  rw [r.stable,m.words_refill,(r.link i).restore,m.refill_refill,m.refill_words]

theorem read (i : m.Index) (f : Query → Ans) (q : Query) (hq : q ∈ m.book.space.cells i) :
    r.old (r.put i f) q = f q := by
  unfold old put
  rw [r.stable,m.words_refill]
  exact (r.link i).lookup _ _ ((r.domain i q).mp hq)

theorem cells (i : m.Index) (f : Query → Ans) :
    m.book.space.cells (r.put i f) = m.book.space.cells i := by
  ext q
  rw [r.domain,r.domain,put,r.stable]

def copies : Copies m.book.space where
  old := r.old
  put := r.put
  domain := r.cells
  price i f := m.price_refill i ((r.link i).write (m.words i) f)
  read := r.read
  localize i f g h := congrArg (m.refill i)
    ((r.link i).restrict (m.words i) f (fun q e => h q ((r.domain i q).mpr e)))
  undo := r.back

#print axioms back
#print axioms read
#print axioms cells
#print axioms copies
end Routes
end
end Uniform2752.Reader.Prep.Measure.Direct
