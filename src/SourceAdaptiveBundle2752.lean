import SourceAdaptive2752

/-! SourceLean2752.md, Use an adaptive partition before attaching vector entries.
The fold argument follows RetainBundle2752. -/
namespace RetainBatch2752
set_option autoImplicit false
variable {α β : Type}

def adaptiveBundle [DecidableEq α] (index : α → Nat) (bits : Nat) (f : α → Vec → Batch β)
    (xs : Batch (α × Nat)) :=
  render f ((adaptive (fun x => index x.1) bits xs).foldr attach [])

theorem adaptiveBundle_eq [DecidableEq α] (index : α → Nat) (bits : Nat) (f : α → Vec → Batch β)
    (xs : Batch (α × Nat)) (F : β → Nat) (P : α → Vec) (len : α → Nat)
    (h : ∀ a V, value F (f a V) = dot (P a) V (len a)) :
    value F (adaptiveBundle index bits f xs) = value (cell P len) xs := by
  have one (x : (α × Nat) × Nat) (ys : Bundles α) :
      value F (render f (attach x ys)) =
        x.2 * cell P len x.1 + value F (render f ys) := by
    rcases x with ⟨⟨a,e⟩,n⟩
    rcases ys with _ | ⟨⟨b,V⟩,ys⟩
    · simp [attach, render, value, h, dot_bump, dot_zero, cell]
    by_cases eq : a=b
    · subst b
      simp only [attach, if_true, render, List.flatMap_cons, append_eq, h, dot_bump,
        cell, Nat.add_assoc]
    · simp [attach, eq, render, append_eq, h, dot_bump, dot_zero, cell]
  have fold (ys : Batch (α × Nat)) :
      value F (render f (ys.foldr attach [])) = value (cell P len) ys := by
    induction ys with
    | nil => rfl
    | cons x ys ih => rw [List.foldr_cons, one, ih]; rfl
  rw [adaptiveBundle, fold, adaptive_eq]

#print axioms adaptiveBundle_eq

end RetainBatch2752
