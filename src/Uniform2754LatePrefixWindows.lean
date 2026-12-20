import Uniform2754LatePrefixInventory

/-! The recent count splits over disjoint windows of final releases.
Companions are counted in the current block only. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n : ℕ} {C R : Finset (Fin n)} {d : Fin n → ℕ} {r : Row}

def segment (R : Finset (Fin n)) (d : Fin n → ℕ) (a b : ℕ) :=
  R.filter fun i => a < d i ∧ d i ≤ b

theorem book_segment (lanes : ∀ i, i ∈ R ↔ i ∉ C ∧ 0 < d i) {a b : ℕ} (le : a ≤ b) :
    (book a C d).card = (book b C d).card + (segment R d a b).card := by
  have eq : book a C d = book b C d ∪ segment R d a b := by
    ext i
    simp only [mem_union,segment,mem_filter,lanes,mem_book]
    by_cases h : i ∈ C
    · simp [h]
    · simp only [h,false_or,not_false_eq_true,true_and]
      omega
  rw [eq]
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨hr,_,up⟩ := mem_filter.mp h
  exact (mem_book.mp hi).elim (lanes i |>.mp hr).1 (not_lt.mpr up)

theorem book_current (lanes : ∀ i, i ∈ R ↔ i ∉ C ∧ 0 < d i)
    (up : ∀ i, d i ≤ r.last+1) :
    book r.block C d = C ∪ segment R d r.block (r.last+1) := by
  ext i
  simp only [mem_union,mem_book,segment,mem_filter,lanes]
  by_cases h : i ∈ C
  · simp [h]
  · simp only [h,false_or,not_false_eq_true,true_and,up,and_true]
    omega

theorem recent_eq (lanes : ∀ i, i ∈ R ↔ i ∉ C ∧ 0 < d i)
    (up : ∀ i, d i ≤ r.last+1) :
    let b := r.block
    (book r.start C d).card =
      (C ∪ segment R d b (r.last+1)).card +
      (segment R d (b-4) b).card + (segment R d (b-8) (b-4)).card +
      if r.last%4 < 2 then (segment R d (b-12) (b-8)).card else 0 := by
  have x := book_segment lanes (show r.block-4 ≤ r.block by omega)
  have y := book_segment lanes (show r.block-8 ≤ r.block-4 by omega)
  have z := book_segment lanes (show r.block-12 ≤ r.block-8 by omega)
  dsimp only
  rw [←book_current lanes up,Row.start]
  split <;> omega

#print axioms recent_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
