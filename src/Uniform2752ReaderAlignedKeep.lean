import Uniform2752ReaderStatusAlign

/-! The live predicate can be any test of the finite exterior record.
For a common record function, no extra marginal premise is needed. -/
namespace Uniform2752.Machine.Completion.Align
open ShrincsGolfCandidate.CodeW OracleComp OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {A E J T : Type} {p : ProbComp A}

theorem same_of_atoms (recAt : J → A → T) (j₀ : J)
    (eq : ∀ j t, Pr[= t | recAt j <$> p] = Pr[= t | recAt j₀ <$> p]) :
    SameLaw p recAt j₀ := by
  intro j f nn
  let g (t : T) := ENNReal.ofReal (f t : ℝ)
  have h : expectedValue (recAt j <$> p) g = expectedValue (recAt j₀ <$> p) g := by
    rw [expectedValue_def, expectedValue_def]
    exact tsum_congr fun t => by rw [eq j t]
  rw [expectedValue_map, expectedValue_map] at h
  exact h

theorem same_of_fixed (recAt : J → A → T) (j₀ : J)
    (fixed : ∀ j a, recAt j a = recAt j₀ a) : SameLaw p recAt j₀ := by
  intro j f nn
  rw [show recAt j = recAt j₀ from funext (fixed j)]

variable (C : E × J → Type) (x : ∀ e j, C (e,j) → A) (recAt : J → A → T) (j₀ : J)

theorem stable (good : J → A → Prop) (keep : T → Prop)
    (factors : ∀ j a, good j a ↔ keep (recAt j a))
    (i : Copies C) (j : J) (c : Local C x recAt j₀ (i,j)) :
    good j (read C x recAt j₀ i j c) ↔ keep (record C x recAt j₀ i) := by
  rw [factors, fixed C x recAt j₀ i j c]

theorem stable_reindex {D : Type} (L : (Copies C × D) × J → Type)
    (index : ∀ i d j, L ((i,d),j) → Local C x recAt j₀ (i,j))
    (good : J → A → Prop) (keep : T → Prop)
    (factors : ∀ j a, good j a ↔ keep (recAt j a))
    (e : Copies C × D) (j : J) (c : L (e,j)) :
    good j (read C x recAt j₀ e.1 j (index e.1 e.2 j c)) ↔
      keep (record C x recAt j₀ e.1) :=
  stable C x recAt j₀ good keep factors _ _ _

end
end Uniform2752.Machine.Completion.Align
