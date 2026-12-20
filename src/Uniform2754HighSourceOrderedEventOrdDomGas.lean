import Uniform2754HighSourceOrderedEventOrdDomWord
import Uniform2754HighSourceOrderedEventOrdSliceStep
import Uniform2754HighSourceOrderedEventOrdRunsOfRS

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000


theorem bonus_image (xi : ℝ) (W : Finset Coord) (T : Finset Site) :
    bonus xi W (T.image cc) = xiW xi T W := by
  have h : (∃ z ∈ T.image cc, z ∈ W) ↔ Meet T W := by simp [Meet]
  simp only [bonus, h, xiW, xiInd]
  split <;> simp

theorem gas_trace {u xi : ℝ} {a : Coord → ℝ} {b : Site → ℝ}
    (hu : 0 ≤ u) (hx : 1 ≤ xi) (ha : ∀ v, 0 ≤ a v) (hb : ∀ x, 0 ≤ b x)
    (hle : ∀ x, b x ≤ a (cc x)) (c : Coord) (W : Finset Coord) :
    gasZ u xi b W nxtRS ≤ tr (total c u xi a W 2049) := by
  let F := fun P => bonus xi W P * tr (oneWord c u a P 2049)
  have hf : ∀ P, 0 ≤ F P := by
    intro P
    have hn := word_nn hu ha c P 2049
    exact mul_nonneg (by unfold bonus; split; exact zero_le_one.trans hx; exact zero_le_one)
      ((hn .E .E).trans (tr_ge hn _))
  have hi : Function.Injective cc := fun _ _ h => cc_inj h
  refine le_trans (b := ∑ T : Finset Site, F (T.image cc)) ?_ ?_
  · unfold gasZ
    apply sum_le_sum
    intro T _
    cases ht : nxtRS T with
    | none => exact hf _
    | some l =>
      have hr := (nxtRS_eq_some.mp ht).1
      have hnf : ¬ IsFull T := by
        intro h
        rw [runsOf_of_full h] at hr
        cases hr
      have ⟨hl,hp⟩ := (nxtRS_eq_some_iff_sites hnf).mp ht
      dsimp only
      unfold F gasWt
      rw [hl, bonus_image, mul_comm (xiW _ _ _), runsOfZ_length]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (weight_trace hu ha hp c))
        (zero_le_one.trans (one_le_xiW hx T W))
      rw [prod_image hi.injOn]
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod (fun x _ => hb x) (fun x _ => hle x)) (pow_nonneg hu _)
  · have hinj : Function.Injective (fun T : Finset Site => T.image cc) :=
      Finset.image_injective hi
    rw [← sum_image hinj.injOn]
    refine le_trans (b := ∑ P ∈ (win c 2049).powerset, F P)
      (sum_le_sum_of_subset_of_nonneg ?_ (fun P _ _ => hf P)) ?_
    · rw [win_full]
      exact fun P _ => mem_powerset.mpr (subset_univ _)
    · simp only [F, tr, total, mul_add, sum_add_distrib, le_refl]

#print axioms gas_trace
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder
