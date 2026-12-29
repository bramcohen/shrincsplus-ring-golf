import ReaderCompletedMaps2752

/-! Match installed destinations across exteriors. See ReaderDestination2752. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW OracleComp
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

variable {A B E J : Type} [Fintype E] [Nonempty E] [DecidableEq E] [DecidableEq J]
    [Fintype J] (C : E × J → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (x : ∀ e j, C (e,j) → A) (install : J → A → B) (y : ∀ e j, C (e,j) → B)

def PreservesInstalled : Prop :=
  ∀ j, ∀ f : B → ℚ, (∀ b, 0 ≤ f b) →
    umean E (fun e => umean (C (e,j)) (fun c => f (y e j c))) =
    umean E (fun e => umean (C (e,j)) (fun c => f (install j (x e j c))))

variable (law : PreservesInstalled C x install y)

include law in
theorem match_installed (j : J) :
    ∃ b : Equiv.Perm (Copies C), ∀ ω,
      install j (pick C x j (b ω)) = pick C y j ω := by
  apply match_law (pick C y j) (fun ω => install j (pick C x j ω))
  intro f nn
  have pre := selected_mean C x j (fun a => f (install j a))
  have same := (selected_mean C y j f).trans ((law j f nn).trans pre.symm)
  rw [same]

include law in
theorem destination_exists {p : ProbComp A} (h : Places C x p) (j₀ : J) :
    ∃ d : Equiv.Perm (Copies C × J), ∀ z, (d z).2 = z.2 ∧
      install z.2 ((base C x h j₀).out (d z).1) = pick C y z.2 z.1 := by
  choose b hb using match_installed C x install y law
  let e : Equiv.Perm (Copies C × J) :=
    { toFun := fun z => (b z.2 z.1, z.2)
      invFun := fun z => ((b z.2).symm z.1, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  refine ⟨e.trans (src C x h j₀), fun z => ?_⟩
  have hs := src_spec C x h j₀ (e z)
  exact ⟨hs.1, (congrArg (install z.2) hs.2).trans (hb z.2 z.1)⟩

#print axioms match_installed
#print axioms destination_exists
end
end Uniform2752.Machine.Completion
