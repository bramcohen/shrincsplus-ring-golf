import Alias29PinAllMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8100
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status} {R : Ranks H}
def quote8 (g : H → Status) (R : Ranks H) :=
  ∑ k ∈ ledger8 g, (size8 R k:ℚ)*tagPrice g k
theorem endBound (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j)) (R : Ranks H) :
    (∑ a ∈ Fintype.piFinset S, finalMean w (p ∘ a) R) ≤ (∏ j, M j)*quote8 g R := by
  obtain ⟨A,ok,h⟩ := finalAverage hu hw old R
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))))
  refine (sum_le_sum (fun t ht => t.flatCap hu old (ok t ht))).trans ((compressed A ok).trans ?_)
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨t,h,rfl⟩ := mem_image.mp hk
    exact tagMem (ok t h)
  exact fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (tagNN g k)
def endQuote (g : H → Status) := avg (quote8 g)
theorem endMeanBound (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j)) :
    (∑ a ∈ Fintype.piFinset S, avg (finalMean w (p ∘ a))) ≤ (∏ j, M j)*endQuote g := by
  simp only [endQuote,avg,←sum_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun R _ => endBound hu hw old R
#print axioms endMeanBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
