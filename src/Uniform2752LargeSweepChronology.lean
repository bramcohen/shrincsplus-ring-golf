import Uniform2752LargeSweepReachable
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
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
end
noncomputable section
set_option autoImplicit false
open Finset
variable {S L X : Type} [Fintype L] [DecidableEq X] [Fintype X]

/-- Stamp sources by processing order, breaking date ties consistently.
An old record can persist one step only at an unassigned label. -/
def chronological (stamp : X → ℕ) : List (Records S L X) → S → ℕ → Prop
  | [], _, _ => True
  | v :: vs, s, t =>
    (∀ l x, v.prev s l = some x → stamp x < t) ∧
    ∀ l, chronological stamp vs (v.next s l) (t+1) ∧
      ∀ w ∈ vs.head?, ∀ j x, w.prev (v.next s l) j = some x → stamp x < t →
        j ≠ l ∧ v.prev s j = some x

theorem absent (stamp : X → ℕ) (vs : List (Records S L X)) (s : S) (t : ℕ)
    (ok : chronological stamp vs s t) (x : X) (old : stamp x < t)
    (gone : ∀ v ∈ vs.head?, ∀ j, v.prev s j ≠ some x) :
    inside vs s (univ.erase x) := by
  induction vs generalizing s t with
  | nil => trivial
  | cons v vs ih =>
    rw [chronological] at ok
    rw [inside]
    have miss := gone v (by simp)
    intro l
    refine ⟨?_,ih _ (t+1) (ok.2 l).1 (by omega) ?_⟩
    · rintro y hy
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      exact miss l hy
    · exact fun w hw j hj => miss j ((ok.2 l).2 w hw j x hj old).2

theorem overwritten_of_order (stamp : X → ℕ) (vs : List (Records S L X)) (s : S) (t : ℕ)
    (ok : chronological stamp vs s t) : overwritten vs s := by
  induction vs generalizing s t with
  | nil => trivial
  | cons v vs ih =>
    rw [chronological] at ok
    rw [overwritten]
    intro l
    refine ⟨?_,ih _ _ (ok.2 l).1⟩
    intro x hx
    have old := ok.1 l x hx
    apply absent stamp vs _ (t+1) (ok.2 l).1 x (by omega)
    intro w hw j hj
    obtain ⟨ne,h⟩ := (ok.2 l).2 w hw j x hj old
    exact ne (v.unique s j l x h hx)

theorem chronological_bound {n : ℕ} (v : Fin n → Records S L X)
    (stamp : X → ℕ) (s : S) (t : ℕ)
    (order : chronological stamp (List.ofFn v) s t) (cap : priced (List.ofFn v) s) :
    assignments ((List.ofFn v).map Records.contact) s ≤
      matchTotal (fun i => (v i).contact) univ :=
  matching_of_overwrite v s (overwritten_of_order _ _ _ _ order) cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
