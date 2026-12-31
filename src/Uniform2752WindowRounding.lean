import Uniform2752WindowProjection

/-! Transfer a rounded checkpoint certificate on nonnegative continuations. -/
namespace Uniform2754.BlockFold.WindowProduct

open Finset
set_option autoImplicit false
variable {H S A C B : Type} [Fintype H] [Fintype S] [DecidableEq S]
  [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]

def Covers (π : H → S) (M : H → A → H → ℚ) (N : S → C → S → ℚ) : Prop :=
  ∀ x a, ∃ c, ∀ s, pushWt univ π (M x a) s ≤ N (π x) c s

theorem cover_best (π : H → S) {M : H → A → H → ℚ} {N : S → C → S → ℚ}
    (h : Covers π M N) {V : Vec S ℚ} (hv : ∀ s, 0 ≤ V s) :
    Vle (best M (V ∘ π)) (best N V ∘ π) := by
  intro x
  obtain ⟨pick, e⟩ := exact_selector M (V ∘ π)
  obtain ⟨c, hc⟩ := h x (pick x)
  rw [e x]
  refine le_trans ?_ (row_le N V (π x) c)
  unfold rowValue
  simp only [Function.comp_apply]
  rw [project_row π (M x (pick x)) V]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hc s) (hv s)

theorem cover_reach (π : H → S) (M : B → H → A → H → ℚ)
    (N : B → S → C → S → ℚ) (h : ∀ b, Covers π (M b) (N b))
    (nn : ∀ b s c t, 0 ≤ N b s c t) (bs : List B)
    {V G : Vec S ℚ} (hv : ∀ s, 0 ≤ V s)
    (r : Reach (fun b => best (N b)) bs V G) :
    Reach (fun b => best (M b)) bs (V ∘ π) (G ∘ π) := by
  induction bs generalizing V with
  | nil => exact fun x => r (π x)
  | cons b bs ih =>
    obtain ⟨U, step, tail⟩ := r
    have hu : ∀ s, 0 ≤ U s := by
      intro s
      obtain ⟨pick, e⟩ := exact_selector (N b) V
      refine le_trans ?_ (step s)
      change 0 ≤ best (N b) V s
      rw [e s]
      exact sum_nonneg fun t _ => mul_nonneg (nn b s (pick s) t) (hv t)
    exact ⟨U ∘ π, fun x => (cover_best π (h b) hv x).trans (step (π x)), ih hu tail⟩

#print axioms cover_best
#print axioms cover_reach

end Uniform2754.BlockFold.WindowProduct
