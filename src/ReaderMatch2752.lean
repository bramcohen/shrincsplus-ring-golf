import Match_CodeWBase
import Mathlib.Data.ENNReal.Inv

/-! ReaderCompletion2752. Match equal-size fibres of two uniform replicas of the same law. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
variable {A Ω J : Type} [Fintype Ω] [Nonempty Ω]

theorem match_law (x y : Ω → A)
    (law : ∀ f : A → ℚ, (∀ a, 0 ≤ f a) →
      ENNReal.ofReal (umean Ω (fun i => f (x i)) : ℝ) =
      ENNReal.ofReal (umean Ω (fun i => f (y i)) : ℝ)) :
    ∃ e : Equiv.Perm Ω, ∀ i, y (e i) = x i := by
  let : DecidableEq A := Classical.typeDecidableEq A
  have hc (a : A) : Fintype.card {i // x i = a} = Fintype.card {i // y i = a} := by
    let f (b : A) : ℚ := if b = a then 1 else 0
    have nn : ∀ b, 0 ≤ f b := by intro b; unfold f; split <;> simp
    have avg (u : Ω → A) : umean Ω (fun i => f (u i)) =
        (Fintype.card {i // u i = a} : ℚ) / Fintype.card Ω := by
      unfold umean f
      rw [Fintype.card_subtype, card_filter]
      push_cast
      simp
    have he := law f nn
    rw [avg x, avg y] at he
    rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at he
    have hrat : (Fintype.card {i // x i = a} : ℚ) / Fintype.card Ω =
        (Fintype.card {i // y i = a} : ℚ) / Fintype.card Ω := by exact_mod_cast he
    exact_mod_cast (div_left_inj' (by positivity : (Fintype.card Ω : ℚ) ≠ 0)).mp hrat
  let b (a : A) := Fintype.equivOfCardEq (hc a)
  refine ⟨(Equiv.sigmaFiberEquiv x).symm.trans
      ((Equiv.sigmaCongrRight b).trans (Equiv.sigmaFiberEquiv y)), fun i => ?_⟩
  exact (b (x i) ⟨i,rfl⟩).2

theorem match_grid (x : J → Ω → A) (j₀ : J)
    (law : ∀ j, ∀ f : A → ℚ, (∀ a, 0 ≤ f a) →
      ENNReal.ofReal (umean Ω (fun i => f (x j i)) : ℝ) =
      ENNReal.ofReal (umean Ω (fun i => f (x j₀ i)) : ℝ)) :
    ∃ e : Equiv.Perm (Ω × J), ∀ z, (e z).2 = z.2 ∧ x j₀ (e z).1 = x z.2 z.1 := by
  choose b hb using fun j => match_law (x j) (x j₀) (law j)
  let e : Equiv.Perm (Ω × J) :=
    { toFun := fun z => (b z.2 z.1, z.2)
      invFun := fun z => ((b z.2).symm z.1, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  exact ⟨e, fun z => ⟨rfl, hb z.2 z.1⟩⟩
#print axioms match_law
#print axioms match_grid
end
end Uniform2752.Machine.Completion
