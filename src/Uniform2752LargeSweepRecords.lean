import Uniform2752LargeSweepReuse

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- Each label stores its last eligible prescription. A source belongs
to at most one label, even when that label also has a later use. -/
structure Records (S L X : Type) [Fintype L] where
  prev : S → L → Option X
  unique : ∀ s, distinct (prev s)
  next : S → L → S
  cost : S → L → ℚ
  basic : S → L → ℚ
  base : ℚ
  extra : X → ℚ
  hc : ∀ s l, 0 ≤ cost s l
  hb : ∀ s l, 0 ≤ basic s l
  he : ∀ x, 0 ≤ extra x
  pos : 0 ≤ base
  total : ∀ s, ∑ l, basic s l ≤ base

variable {S L X : Type} [Fintype L] [DecidableEq X]

def Records.contact (v : Records S L X) : Contact S L X where
  next := v.next
  cost := v.cost
  base := v.base
  excess := v.extra
  split s t l := match t with
    | none => v.basic s l
    | some x => if v.prev s l = some x then v.extra x else 0
  hc := v.hc
  hb := v.pos
  he := v.he
  hs s t l := by
    cases t with
    | none => exact v.hb s l
    | some x =>
      by_cases h : v.prev s l = some x <;> simp [h,v.he]
  capped := v.total
  forced s x := by
    classical
    by_cases h : ∃ l, v.prev s l = some x
    · obtain ⟨l,hl⟩ := h
      rw [sum_eq_single_of_mem l (mem_univ _)]
      · exact (if_pos hl).le
      · intro j _ hj
        exact if_neg fun eq => hj (v.unique s j l x eq hl)
    · have hn : ∀ l, v.prev s l ≠ some x := fun l hl => h ⟨l,hl⟩
      simp [hn,v.he]

theorem Records.split_bound (v : Records S L X) (s : S) (l : L) (A : Finset X)
    (available : ∀ x, v.prev s l = some x → x ∈ A)
    (bound : v.cost s l ≤ v.basic s l + (v.prev s l).elim 0 v.extra) :
    v.cost s l ≤ v.contact.split s none l + ∑ x ∈ A, v.contact.split s (some x) l := by
  refine bound.trans (add_le_add le_rfl ?_)
  cases eq : v.prev s l with
  | none => exact sum_nonneg fun x _ => v.contact.hs s _ l
  | some x =>
    have h := single_le_sum (f := fun y => v.contact.split s (some y) l)
      (fun y _ => v.contact.hs s _ l) (available x eq)
    exact le_trans (if_pos eq).symm.le h

#print axioms Records.split_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
