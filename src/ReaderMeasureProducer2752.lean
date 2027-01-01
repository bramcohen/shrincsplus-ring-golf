import ReaderMeasureProcedure2752
import ReaderMeasurePlaced2752

/-! Only the free-set computation must be tied to the book to produce
a stable placement. See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Direct
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images OracleComp
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients

variable {D : Finset Query} {coin : Draw} {J V : Type} [Fintype J]
    (m : Direct D coin J V) (code : m.Index → OracleComp HashSpec (Proposal D))

def procedure (i : m.Index) := code (m.edit i (fun _ => 0))

def computes := ∀ i : m.Index,
  m.book.space.cells i = (Proposal.report (m.procedure code i) i.1.2.2).free

def produce (ok : m.computes code) : Placement m where
  send i := Proposal.route (m.procedure code i) i.1.2.2
  single i := (Proposal.report (m.procedure code i) i.1.2.2).single
    (Proposal.trace (m.procedure code i) i.1.2.2)
  inside i a q h := by
    rw [ok i]
    exact (((Proposal.report (m.procedure code i) i.1.2.2).accepted
      (Proposal.trace (m.procedure code i) i.1.2.2) a q).mp h).2.2.1
  stable i y keep := by
    rw [ok (m.edit i y),ok i]
    exact Proposal.stable (m.procedure code i) i.1.2.2 y keep

variable (ok : m.computes code)

theorem protected_read (i : m.Index) (d : D)
    (h : d.val ∈ Proposal.trace (m.procedure code i) i.1.2.2) :
    (m.produce code ok).send i d = none :=
  (Proposal.report (m.procedure code i) i.1.2.2).observed _ d h

theorem readback (n : ℕ) (b : m.pad.book.space.Leaf n) (d : D) (q : Query)
    (h : let i := m.drop b.1
         let p := m.procedure code i
         (Proposal.report p i.1.2.2).Accept (Proposal.trace p i.1.2.2) d q) :
    (((m.produce code ok).routes.projection n).key b).2.2 d = m.pad.book.table n b q := by
  let i := m.drop b.1
  let p := m.procedure code i
  exact (m.produce code ok).answer n b d q
    (((Proposal.report p i.1.2.2).accepted (Proposal.trace p i.1.2.2) d q).mpr h)

#print axioms produce
#print axioms protected_read
#print axioms readback
end
end Uniform2752.Reader.Prep.Measure.Direct
