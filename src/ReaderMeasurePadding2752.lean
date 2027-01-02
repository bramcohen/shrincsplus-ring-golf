import ReaderMeasureRange2752
import ReaderMeasureRoutes2752

/-! An independent finite array, invisible to the old physical book.
See ReaderMeasureSpace2752, Completing the partial source placement. -/
namespace Uniform2752.Reader.Prep.Measure.Direct
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients
variable {D : Finset Query} {coin : Draw} {J V : Type} [Fintype J]
    (m : Direct D coin J V)

def pool : Finset Query := univ.biUnion m.book.space.cells

theorem bound (i : m.Index) : m.book.space.cells i ⊆ m.pool :=
  fun _ hq => mem_biUnion.mpr ⟨i,mem_univ _,hq⟩

def pad : Direct D coin (J ⊕ ↥m.pool) V where
  data := m.data
  plan := m.plan
  options := m.options
  opening := m.opening
  genuine a j z := m.genuine a j (fun k => z (.inl k))
  tree := m.tree

def drop (i : m.pad.Index) : m.Index :=
  ⟨i.1,i.2.1,fun j => i.2.2 (.inl j)⟩

def edit (i : m.Index) (y : D → Ans) : m.Index :=
  ⟨⟨i.1.1,i.1.2.1,y⟩,i.2⟩

theorem same_cells (i : m.pad.Index) :
    m.pad.book.space.cells i = m.book.space.cells (m.drop i) := rfl

theorem same_site (i : m.pad.Index) :
    m.pad.book.atIndex i = m.book.atIndex (m.drop i) := rfl

structure Placement where
  send : m.Index → ↥D → Option Query
  single : ∀ i, Pairing.Single (send i)
  inside : ∀ i a q, send i a = some q → q ∈ m.book.space.cells i
  stable : ∀ i (y : D → Ans), (∀ d, send i d = none → y d = i.1.2.2 d) →
    send (m.edit i y) = send i ∧ m.book.space.cells (m.edit i y) = m.book.space.cells i

#print axioms bound
#print axioms same_cells
#print axioms same_site
end
end Uniform2752.Reader.Prep.Measure.Direct
