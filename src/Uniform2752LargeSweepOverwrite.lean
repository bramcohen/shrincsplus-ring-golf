import Uniform2752LargeSweepReachable

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {S L X : Type} [Fintype L] [DecidableEq X] [Fintype X]

/-- All future records stay inside the given set. -/
def inside : List (Records S L X) → S → Finset X → Prop
  | [], _, _ => True
  | v :: vs, s, A => ∀ l, (∀ x, v.prev s l = some x → x ∈ A) ∧
      inside vs (v.next s l) A

/-- After a label is assigned its old record never appears in the
suffix. The condition is independent of the chosen matching. -/
def overwritten : List (Records S L X) → S → Prop
  | [], _ => True
  | v :: vs, s => ∀ l,
      (∀ x, v.prev s l = some x → inside vs (v.next s l) (univ.erase x)) ∧
        overwritten vs (v.next s l)

def priced : List (Records S L X) → S → Prop
  | [], _ => True
  | v :: vs, s => ∀ l,
      v.cost s l ≤ v.basic s l + (v.prev s l).elim 0 v.extra ∧ priced vs (v.next s l)

theorem inside_erase (vs : List (Records S L X)) (s : S) (A : Finset X) (x : X)
    (h : inside vs s A) (gone : inside vs s (univ.erase x)) : inside vs s (A.erase x) := by
  induction vs generalizing s with
  | nil => trivial
  | cons v vs ih =>
    rw [inside] at h gone ⊢
    exact fun l => ⟨fun y hy =>
      mem_erase.mpr ⟨(mem_erase.mp ((gone l).1 y hy)).1,(h l).1 y hy⟩,
      ih _ (h l).2 (gone l).2⟩

theorem reachable_of_overwrite (vs : List (Records S L X)) (s : S) (A : Finset X)
    (avail : inside vs s A) (fresh : overwritten vs s) (cap : priced vs s) :
    reachable vs s A := by
  induction vs generalizing s A with
  | nil => trivial
  | cons v vs ih =>
    rw [inside] at avail
    rw [overwritten] at fresh
    rw [priced] at cap
    rw [reachable]
    intro l
    refine ⟨(cap l).1,fun _ => ih _ _ (avail l).2 (fresh l).2 (cap l).2,?_⟩
    intro x hx
    exact ⟨(avail l).1 x hx,fun _ =>
      ih _ _ (inside_erase _ _ _ _ (avail l).2 ((fresh l).1 x hx)) (fresh l).2 (cap l).2⟩

theorem inside_all (vs : List (Records S L X)) (s : S) : inside vs s univ := by
  induction vs generalizing s with
  | nil => trivial
  | cons v vs ih => exact fun _ => ⟨fun _ _ => mem_univ _,ih _⟩

theorem matching_of_overwrite {n : ℕ} (v : Fin n → Records S L X) (s : S)
    (fresh : overwritten (List.ofFn v) s) (cap : priced (List.ofFn v) s) :
    assignments ((List.ofFn v).map Records.contact) s ≤
      matchTotal (fun i => (v i).contact) univ :=
  records_matching v s _ (reachable_of_overwrite _ _ _ (inside_all _ _) fresh cap)

#print axioms matching_of_overwrite
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
