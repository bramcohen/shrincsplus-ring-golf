import Uniform2754HighSourceOrderedEventOrdPinFlow

/-! Substitute a polynomial on a small set of colors for each pin.
Convolution insists on disjoint pin sets. Multiplying after projection
can additionally reuse a pin with different colors, giving an upper bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def project (D : Finset α) (w : α → PinFlow β) (f : PinFlow α) : PinFlow β :=
  ∑ U ∈ D.powerset, C (f.coeff U) * ∏ i ∈ U, w i

variable (D : Finset α) {w : α → PinFlow β} {f g : PinFlow α}

theorem project_nonneg (hw : ∀ i, 0 ≤ w i) (hf : 0 ≤ f) : 0 ≤ project D w f :=
  sum_nonneg fun U _ => mul_nonneg (C_nonneg (coeff_nonneg hf U)) (prod_nonneg fun i _ => hw i)

theorem project_mul_le (hw : ∀ i, 0 ≤ w i) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    project D w (f*g) ≤ project D w f * project D w g := by
  let S := D.powerset.sigma (fun U => U.powerset)
  let j : (Σ _ : Finset α, Finset α) → Finset α × Finset α :=
    fun x => (x.2, x.1 \ x.2)
  let F : Finset α × Finset α → PinFlow β := fun x =>
    (C (f.coeff x.1) * ∏ i ∈ x.1, w i) * (C (g.coeff x.2) * ∏ i ∈ x.2, w i)
  have sub : S.image j ⊆ D.powerset ×ˢ D.powerset := by
    intro x hx
    obtain ⟨⟨U,A⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,ha⟩ := mem_sigma.mp h
    have hU : U ⊆ D := mem_powerset.mp hu
    exact mem_product.mpr ⟨mem_powerset.mpr ((mem_powerset.mp ha).trans hU),
      mem_powerset.mpr (sdiff_subset.trans hU)⟩
  have inj : Set.InjOn j S := by
    rintro ⟨U,A⟩ hu ⟨V,B⟩ hv he
    have e : A = B := congrArg Prod.fst he
    subst B
    have e' : U \ A = V \ A := congrArg Prod.snd he
    have hU : A ⊆ U := mem_powerset.mp (mem_sigma.mp hu).2
    have hV : A ⊆ V := mem_powerset.mp (mem_sigma.mp hv).2
    have : U = V := by rw [← sdiff_union_of_subset hU, e', sdiff_union_of_subset hV]
    subst V
    rfl
  calc
    _ = ∑ x ∈ S.image j, F x := by
      rw [sum_image inj]
      unfold S
      rw [sum_sigma]
      unfold project
      refine sum_congr rfl fun U _ => ?_
      rw [mul_coeff,map_sum,sum_mul]
      refine sum_congr rfl fun A ha => ?_
      dsimp [F,j]
      rw [map_mul, mul_mul_mul_comm (C (f.coeff A)) (∏ i ∈ A, w i),
        mul_comm (∏ i ∈ A, w i),prod_sdiff (mem_powerset.mp ha)]
    _ ≤ ∑ x ∈ D.powerset ×ˢ D.powerset, F x := by
      refine sum_le_sum_of_subset_of_nonneg sub fun x _ _ => ?_
      exact mul_nonneg (mul_nonneg (C_nonneg (coeff_nonneg hf _)) (prod_nonneg fun i _ => hw i))
        (mul_nonneg (C_nonneg (coeff_nonneg hg _)) (prod_nonneg fun i _ => hw i))
    _ = _ := by
      rw [sum_product]
      unfold project
      simp only [sum_mul,mul_sum,F]
      exact sum_comm

theorem project_mono (hw : ∀ i, 0 ≤ w i) (h : f ≤ g) :
    project D w f ≤ project D w g := by
  refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hw i)
  apply le_def.mpr
  intro A
  rw [C_coeff,C_coeff]
  split_ifs
  · exact le_def.mp h U
  · exact le_rfl

theorem project_C (w : α → PinFlow β) (c : ℝ) : project D w (C c) = C c := by
  unfold project
  rw [sum_eq_single ∅]
  · simp [C_coeff]
  · intro U _ h
    simp [C_coeff,h]
  · simp

theorem project_X_le (hw : ∀ i, 0 ≤ w i) (p : α) : project D w (X p) ≤ w p := by
  unfold project
  by_cases hp : p ∈ D
  · rw [sum_eq_single {p}]
    · simp [X]
    · intro U _ h
      simp [X,h]
    · simp [hp]
  · rw [sum_eq_zero]
    · exact hw p
    · intro U hU
      have h : U ≠ {p} := by
        rintro rfl
        exact hp (mem_powerset.mp hU (mem_singleton_self p))
      simp [X,h]

omit [DecidableEq α] in
theorem project_add (w : α → PinFlow β) (f g : PinFlow α) :
    project D w (f+g) = project D w f + project D w g := by
  simp only [project,add_coeff,map_add,add_mul,sum_add_distrib]

theorem project_prod_le {ι : Type} (s : Finset ι) (F : ι → PinFlow α)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ j ∈ s, 0 ≤ F j) :
    project D w (∏ j ∈ s, F j) ≤ ∏ j ∈ s, project D w (F j) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [map_one,prod_empty] using (project_C D w 1).le
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have hi' := hf i (mem_insert_self i s)
    have hs : ∀ j ∈ s, 0 ≤ F j := fun j hj => hf j (mem_insert_of_mem hj)
    exact (project_mul_le D hw hi' (prod_nonneg hs)).trans
      (mul_le_mul_of_nonneg_left (ih hs) (project_nonneg D hw hi'))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
