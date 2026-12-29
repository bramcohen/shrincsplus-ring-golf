import Uniform2752LargeSweepOverwrite

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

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

#print axioms chronological_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
