import Uniform2752LargeSweepRecords

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {S L X : Type} [Fintype L] [DecidableEq X]

/-- The same prefix invariant is checked on the capped branch and on
the unique excess branch, where the old record is no longer available. -/
def reachable : List (Records S L X) → S → Finset X → Prop
  | [], _, _ => True
  | v :: vs, s, A => ∀ l,
      v.cost s l ≤ v.basic s l + (v.prev s l).elim 0 v.extra ∧
      (0 < v.basic s l → reachable vs (v.next s l) A) ∧
      ∀ x, v.prev s l = some x → x ∈ A ∧
        (0 < v.extra x → reachable vs (v.next s l) (A.erase x))

theorem legal_of_reachable (vs : List (Records S L X)) (s : S) (A : Finset X)
    (ok : reachable vs s A) : legal (vs.map Records.contact) s A := by
  induction vs generalizing s A with
  | nil => trivial
  | cons v vs ih =>
    rw [reachable] at ok
    rw [List.map_cons,legal]
    refine ⟨fun l => v.split_bound s l A (fun x hx => ((ok l).2.2 x hx).1) (ok l).1,
      fun l hl => ih _ _ ((ok l).2.1 hl),?_⟩
    intro x _ l hl
    change 0 < (if v.prev s l = some x then v.extra x else 0) at hl
    split at hl
    · rename_i eq
      exact ih _ _ (((ok l).2.2 x eq).2 hl)
    · exact (lt_irrefl _ hl).elim

theorem records_matching [Fintype X] {n : ℕ} (v : Fin n → Records S L X) (s : S)
    (A : Finset X) (ok : reachable (List.ofFn v) s A) :
    assignments ((List.ofFn v).map Records.contact) s ≤
      matchTotal (fun i => (v i).contact) A := by
  have h := legal_of_reachable _ _ _ ok
  rw [List.map_ofFn] at h ⊢
  exact assignment_matching _ _ _ h

#print axioms records_matching
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
