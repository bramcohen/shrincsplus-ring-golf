import ReaderMeasureSwap2752

/-! Implement Copies by a normalized coordinate split. See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage
open Alias29.U2752.Coupled (Cells fillFree)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 23000

structure Split (s : Space) where
  R : Type
  N : R → Finset Query
  coord : s.Fine ≃ Σ r, Words (N r)
  domain : ∀ i, s.cells i = N (coord i).1
  price : ∀ i j, (coord i).1 = (coord j).1 → s.price i = s.price j
  column : ∀ i j, (coord i).1 = (coord j).1 → i.2.1 = j.2.1

namespace Split
variable {s : Space} (a : Split s)

def old (i : s.Fine) := fillFree (fun _ => 0) (a.coord i).2

def put (i : s.Fine) (f : Query → Ans) :=
  a.coord.symm ⟨(a.coord i).1,fun q => f q.val⟩

theorem retained (i : s.Fine) (f : Query → Ans) :
    (a.coord (a.put i f)).1 = (a.coord i).1 := by
  simp only [put,Equiv.apply_symm_apply]

theorem back (i : s.Fine) (f : Query → Ans) : a.put (a.put i f) (a.old i) = i := by
  apply a.coord.injective
  simp only [put,Equiv.apply_symm_apply,old]
  have e : (fun q : Cells (a.N (a.coord i).1) =>
      fillFree (fun _ => 0) (a.coord i).2 q.val) = (a.coord i).2 := by
    funext q
    rw [fillFree,dif_pos q.property]
  rw [e] <;> rfl

def copies : Copies s where
  old := a.old
  put := a.put
  domain i f := by rw [a.domain,a.domain,a.retained]
  price i f := a.price _ _ (a.retained i f)
  read i f q hq := by
    rw [a.domain] at hq
    simp only [old,put,Equiv.apply_symm_apply,fillFree,dif_pos hq]
  localize i f g same := by
    have e : (fun q : Cells (a.N (a.coord i).1) => f q.val) = fun q => g q.val := by
      funext q
      exact same q.val ((a.domain i).symm ▸ q.property)
    unfold put
    rw [e]
  undo := a.back

theorem context (n : ℕ) (b : s.Leaf n) :
    (a.coord (a.copies.perm n b).1).1 = (a.coord b.1).1 :=
  a.retained b.1 (fillFree (a.old b.1) b.2.1)

theorem same_column (n : ℕ) (b : s.Leaf n) :
    s.column n (a.copies.perm n b) = s.column n b :=
  a.column _ _ (a.context n b)

#print axioms retained
#print axioms back
#print axioms context
#print axioms same_column
end Split
end
end Uniform2752.Reader.Prep.Measure
