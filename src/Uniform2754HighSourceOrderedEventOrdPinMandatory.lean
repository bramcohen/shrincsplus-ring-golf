import Uniform2754HighSourceOrderedEventOrdPinGateLayer

/-! Concrete gate cover with a set of mandatory pins and a nonnegative
price for each possible assignment of a color to a site. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {α β : Type} [DecidableEq α] [DecidableEq β]
open ForestMass ForestJoint

def colors (A : Finset β) (r : β → ℝ) : PinFlow β :=
  ∑ b ∈ A, C (r b) * X b

theorem colors_nonneg {A : Finset β} {r : β → ℝ} (h : ∀ b ∈ A, 0 ≤ r b) :
    0 ≤ colors A r :=
  sum_nonneg fun b hb => mul_nonneg (C_nonneg (h b hb)) (X_nonneg _)

theorem colors_degree (A : Finset β) (r : β → ℝ) : ofDegree 1 (colors A r) := by
  intro U hU
  rw [colors,sum_coeff]
  refine sum_eq_zero fun b _ => ?_
  have h : U ≠ {b} := fun e => hU (by rw [e,card_singleton])
  simp [C_mul_coeff,X,h]

theorem colors_at {A : Finset β} {b : β} (h : b ∈ A) (r : β → ℝ) :
    (colors A r).coeff {b} = r b := by
  rw [colors,sum_coeff,sum_eq_single_of_mem b h]
  · simp [C_mul_coeff,X]
  · intro c _ hne
    simp [C_mul_coeff,X,Ne.symm hne]

namespace Gates

def mandatory (R : ℕ → Finset Site) (F : Finset Pin) : Gates where
  hidden i := i ∉ F
  legal t x c := x ∈ R t ∨
    ((∀ y, c ∈ kids {y} → y ∉ R t) ∧
      ∀ y, c ∈ kids {y} → (t,y) ∈ F → x ≤ y)

theorem mandatory_admits (R : ℕ → Finset Site) {F U : Finset Pin} (h : F ⊆ U) :
    (mandatory R F).Admits R U := by
  refine ⟨fun i hi hm => hi (h hm),?_⟩
  intro t x c hc
  rcases hc with hx | ⟨hn,hc⟩
  · exact Or.inl hx
  · exact Or.inr ⟨hn,fun y hy hf => (hc y hy (h hf)).2⟩

theorem color_bound {ι : Type} {E : Field} (N : ℕ) (R : ℕ → Finset Site)
    (D : Finset Pin) (A : Finset β) (s : Finset ι)
    (F : ι → Finset Pin) (r : ι → Pin → β → ℝ) (cost : Finset Pin → ℝ)
    (he : ∀ t x, 0 ≤ E t x) (hr : ∀ j ∈ s, ∀ i, ∀ b ∈ A, 0 ≤ r j i b)
    (hc : ∀ U ∈ D.powersetCard A.card, cost U ≤
      ∑ j ∈ s, if F j ⊆ U then (∏ i ∈ U, colors A (r j i)).coeff A else 0) :
    (∑ U ∈ D.powersetCard A.card, (bundles R (fun _ => 0) U E N).coeff U * cost U) ≤
      ∑ j ∈ s, ((mandatory R (F j)).forest R E (fun i => colors A (r j i)) N).coeff A := by
  refine layer_le D A s (fun j => mandatory R (F j)) (fun j i => colors A (r j i))
    cost he (fun j hj i => colors_nonneg (hr j hj i)) (fun _ _ _ => colors_degree _ _) ?_
  intro U hU
  refine (hc U hU).trans (sum_le_sum fun j hj => ?_)
  by_cases h : F j ⊆ U
  · rw [if_pos h,if_pos (mandatory_admits R h)]
  · rw [if_neg h]
    split
    · exact coeff_nonneg (prod_nonneg fun i _ => colors_nonneg (hr j hj i)) _
    · exact le_rfl

#print axioms color_bound
end Gates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
