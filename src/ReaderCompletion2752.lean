import Match_CodeWBase

/-! ReaderCompletion2752. Split the completion product at the selected
coordinate, allowing a different finite kernel for every exterior and pair. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {E J : Type} [DecidableEq E] [DecidableEq J]
    (C : E × J → Type)

abbrev Copies := E × (∀ i, C i)

def pick {A : Type} (x : ∀ e j, C (e,j) → A) (j : J) (ω : Copies C) : A :=
  x ω.1 j (ω.2 (ω.1, j))

theorem selected_mean [Fintype E] [Fintype J] [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {A : Type} (x : ∀ e j, C (e,j) → A) (j : J) (f : A → ℚ) :
    umean (Copies C) (fun ω => f (pick C x j ω)) =
      umean E (fun e => umean (C (e,j)) (fun c => f (x e j c))) := by
  rw [umean_prod]
  refine umean_congr fun e => ?_
  exact (umean_equiv (Equiv.piSplitAt (e,j) C) (fun p => f (x e j p.1))).trans
    (umean_prod_fst (fun c => f (x e j c)))

variable (step : ∀ e j, C (e,j) → C (e,j))

def changeAt (e : E) (j : J) (v : ∀ i, C i) : ∀ i, C i :=
  (Equiv.piSplitAt (e,j) C).symm
    (step e j (v (e,j)), (Equiv.piSplitAt (e,j) C v).2)

def moved (z : Copies C × J) : Copies C × J :=
  ((z.1.1, changeAt C step z.1.1 z.2 z.1.2), z.2)

theorem moved_injective (inj : ∀ e j, Function.Injective (step e j)) :
    Function.Injective (moved C step) := by
  rintro ⟨⟨e,v⟩,j⟩ ⟨⟨e',v'⟩,j'⟩ h
  have he : e = e' := congrArg (fun z => z.1.1) h
  have hj : j = j' := congrArg Prod.snd h
  subst e'
  subst j'
  have hv : changeAt C step e j v = changeAt C step e j v' :=
    congrArg (fun z => z.1.2) h
  have pair := Prod.mk.inj ((Equiv.piSplitAt (e,j) C).symm.injective hv)
  have eq : v = v' := (Equiv.piSplitAt (e,j) C).injective
    (Prod.ext (inj e j pair.1) pair.2)
  rw [eq]

theorem pick_moved {A : Type} (x : ∀ e j, C (e,j) → A) (z : Copies C × J) :
    pick C x z.2 (moved C step z).1 =
      x z.1.1 z.2 (step z.1.1 z.2 (z.1.2 (z.1.1,z.2))) := by
  let d := Equiv.piSplitAt (z.1.1,z.2) C
  exact congrArg (fun p => x z.1.1 z.2 p.1)
    (d.apply_symm_apply (step z.1.1 z.2 (z.1.2 (z.1.1,z.2)), (d z.1.2).2))
#print axioms selected_mean
#print axioms moved_injective
#print axioms pick_moved
end
end Uniform2752.Machine.Completion
