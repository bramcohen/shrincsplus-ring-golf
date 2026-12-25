import Uniform2752LevelsPlan

/-! Statement and proofs; built by the lead before landing.

`Uniform2752.LevelsPlan.toTrees : Reuse.Tree.Shape → Trees.Shape` maps `leaf n ↦ leaf n` and
`join m n t a b ↦ join m n t (toTrees a) (toTrees b)`: both inductives have the same two
constructors with the same fields, so `toTrees` is injective (no restriction needed). -/

namespace Uniform2752.ToTreesInj
set_option autoImplicit false

theorem toTrees_injective : Function.Injective Uniform2752.LevelsPlan.toTrees := by
  intro a
  induction a with
  | leaf n =>
    intro b h
    cases b with
    | leaf n' =>
      simp [Uniform2752.LevelsPlan.toTrees] at h
      subst h
      rfl
    | join m' n' t' a' b' =>
      simp [Uniform2752.LevelsPlan.toTrees] at h
  | join m n t a b iha ihb =>
    intro c h
    cases c with
    | leaf n' =>
      simp [Uniform2752.LevelsPlan.toTrees] at h
    | join m' n' t' a' b' =>
      simp [Uniform2752.LevelsPlan.toTrees] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      subst h1 h2 h3
      rw [iha a' h4, ihb b' h5]

#print axioms Uniform2752.ToTreesInj.toTrees_injective

end Uniform2752.ToTreesInj
