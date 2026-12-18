import Uniform2754HighSourceOrderedLayer
import Uniform2754HighSourceOrderedTrue
/-!
Product domination for monotone FUNCTIONS (amine-s1), step P1.  DRAFT, UNTESTED (not built).  No `sorry`.

`prod_dominates` handled the indicator of an increasing event.  The census bound needs the integrand `indicator(event(r)) * F(count(e))`, a nonnegative function that is
monotone in the product order (resolution vector ordered pointwise, end status discrete), so the layer cake `dominates_sum_mono` replaces the up-set step in `swap_one`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

theorem swap_one_fn {ι α : Type} [DecidableEq ι] [Fintype ι] [Fintype α] [Preorder α] (μ ν : ι → α → ℚ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ i x, 0 ≤ ν i x) (hd : ∀ i, Dominates (μ i) (ν i))
    (G : (ι → α) → ℚ) (hG0 : ∀ f, 0 ≤ G f) (hG : ∀ f g : ι → α, (∀ i, f i ≤ g i) → G f ≤ G g)
    (T : Finset ι) (j : ι) (hj : j ∉ T) :
    ∑ f : ι → α, (∏ i, if i ∈ T then ν i (f i) else μ i (f i)) * G f ≤
    ∑ f : ι → α, (∏ i, if i ∈ insert j T then ν i (f i) else μ i (f i)) * G f := by
  have h1 : ∀ f : ι → α, (∏ i, if i ∈ T then ν i (f i) else μ i (f i)) =
      μ j (f j) * ∏ i ∈ Finset.univ.erase j, (if i ∈ T then ν i (f i) else μ i (f i)) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i ∈ T then ν i (f i) else μ i (f i))
      (Finset.mem_univ j)]
    simp [hj]
  have h2 : ∀ f : ι → α, (∏ i, if i ∈ insert j T then ν i (f i) else μ i (f i)) =
      ν j (f j) * ∏ i ∈ Finset.univ.erase j, (if i ∈ T then ν i (f i) else μ i (f i)) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i ∈ insert j T then ν i (f i) else μ i (f i))
      (Finset.mem_univ j)]
    simp only [Finset.mem_insert, true_or, if_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [hij]
  simp_rw [h1, h2]
  rw [← Equiv.sum_comp (splitAt j).symm, ← Equiv.sum_comp (splitAt j).symm,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun r _ => ?_
  have hfj : ∀ x : α, (splitAt j).symm (x, r) j = x := by intro x; simp [splitAt]
  have hfk : ∀ (x y : α) (k : ι), k ≠ j → (splitAt j).symm (x, r) k = (splitAt j).symm (y, r) k := by
    intro x y k hk; simp [splitAt, hk]
  by_cases hne : Nonempty α
  · obtain ⟨x0⟩ := hne
    set Rr : (ι → α) → ℚ := fun f => ∏ i ∈ Finset.univ.erase j, (if i ∈ T then ν i (f i) else μ i (f i)) with hRr
    have hc : ∀ x : α, Rr ((splitAt j).symm (x, r)) = Rr ((splitAt j).symm (x0, r)) := by
      intro x
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [hfk x x0 i (Finset.ne_of_mem_erase hi)]
    have hc0 : 0 ≤ Rr ((splitAt j).symm (x0, r)) :=
      Finset.prod_nonneg fun i _ => by split_ifs <;> first | exact hν _ _ | exact hμ _ _
    have gm : ∀ x y : α, x ≤ y → G ((splitAt j).symm (x, r)) ≤ G ((splitAt j).symm (y, r)) := by
      intro x y hxy
      refine hG _ _ (fun i => ?_)
      by_cases hi : i = j
      · subst hi; simpa [hfj] using hxy
      · rw [hfk x y i hi]
    have hdom := dominates_sum_mono (hd j) (fun x => G ((splitAt j).symm (x, r))) (fun x => hG0 _) gm
    have eμ : ∑ x : α, μ j ((splitAt j).symm (x, r) j) *
        (Rr ((splitAt j).symm (x, r)) * G ((splitAt j).symm (x, r))) =
        Rr ((splitAt j).symm (x0, r)) * ∑ x : α, μ j x * G ((splitAt j).symm (x, r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hc x, hfj x]; ring
    have eν : ∑ x : α, ν j ((splitAt j).symm (x, r) j) *
        (Rr ((splitAt j).symm (x, r)) * G ((splitAt j).symm (x, r))) =
        Rr ((splitAt j).symm (x0, r)) * ∑ x : α, ν j x * G ((splitAt j).symm (x, r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hc x, hfj x]; ring
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left hdom hc0) (le_of_eq ?_))
    · simp only [mul_assoc]
      exact eμ
    · simp only [mul_assoc]
      exact eν.symm
  · haveI : IsEmpty α := not_nonempty_iff.mp hne
    simp

/-- **Product domination for monotone functions.** -/
theorem prod_dominates_fn {ι α : Type} [DecidableEq ι] [Fintype ι] [Fintype α] [Preorder α]
    (μ ν : ι → α → ℚ) (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ i x, 0 ≤ ν i x)
    (hd : ∀ i, Dominates (μ i) (ν i))
    (G : (ι → α) → ℚ) (hG0 : ∀ f, 0 ≤ G f) (hG : ∀ f g : ι → α, (∀ i, f i ≤ g i) → G f ≤ G g) :
    ∑ f : ι → α, (∏ i, μ i (f i)) * G f ≤ ∑ f : ι → α, (∏ i, ν i (f i)) * G f := by
  have hS : ∀ T : Finset ι,
      ∑ f : ι → α, (∏ i, if i ∈ (∅ : Finset ι) then ν i (f i) else μ i (f i)) * G f ≤
      ∑ f : ι → α, (∏ i, if i ∈ T then ν i (f i) else μ i (f i)) * G f := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact le_rfl
    | insert j T hj ih => exact le_trans ih (swap_one_fn μ ν hμ hν hd G hG0 hG T j hj)
  simpa [Finset.mem_univ] using hS Finset.univ

#print axioms prod_dominates_fn
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
