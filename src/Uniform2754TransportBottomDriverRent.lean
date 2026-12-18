import Uniform2754TransportBottomDriverAction
namespace Uniform2754.Menu.Transport.Probe
open Finset Fintype
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option exponentiation.threshold 550
variable {D : Type} [Fintype D] [DecidableEq D] (E : D → Finset Label)
    (small : ∀ i, (E i).card ≤ 24)
variable (q : Query D) (active : (D → Label) → Prop) [DecidablePred active]
def rent (x : D → Label) : ℚ := if active x then ceiling else 0

include small in
theorem rented (blind : Blind E q)
    (live : ∀ x ∈ box E, hit q x → ∀ y ∈ box E, (∀ j, j ≠ (q x).1 → x j = y j) → active y) :
    (∑ x ∈ box E, weight E x * debit q x) ≤ ∑ x ∈ box E, weight E x * rent active x := by
  have inj : Set.InjOn (edit q) ↑(edits E q) := by
    intro a ha b hb e
    have ha' := recover E q blind ha
    have hb' := recover E q blind hb
    dsimp only at ha' hb'
    rw [e] at ha'
    exact ha'.symm.trans hb'
  have sub : (edits E q).image (edit q) ⊆ (box E).filter active := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,h⟩ := mem_filter.mp (mem_sigma.mp hp).1
    exact mem_filter.mpr ⟨legal E q hp,live _ hx h _ (legal E q hp)
      (fun j hj => (Function.update_of_ne hj _ _).symm)⟩
  have bound : (∑ p ∈ edits E q, weight E (edit q p)) ≤ ∑ x ∈ (box E).filter active, weight E x := by
    rw [← sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => positive E small x)
  have hc : 0 ≤ ceiling := div_nonneg exact_limits.1 (sub_pos.mpr exact_limits.2.1).le
  simp only [rent,mul_ite,mul_zero,←sum_filter,←sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound hc)
  rw [sum_mul,edits,Finset.sum_sigma]
  simp only [debit,mul_ite,mul_one,mul_zero,← sum_filter]
  refine sum_le_sum ?_
  intro x _
  calc
    weight E x = ∑ u ∈ allowed E (q x).1, weight E x * atom E (q x).1 u := by
      rw [← mul_sum,sum_atom E small,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      rw [transfer]
      exact mul_le_mul_of_nonneg_left (limits E small _ _).2 (positive E small _)

#print axioms rented
end
end Uniform2754.Menu.Transport.Probe
