import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
open Finset
noncomputable section
set_option maxHeartbeats 600000

/-- The subset may enforce arbitrary collisions or exclusions. All relaxed
rows still refer to the same list of offered labels. -/
theorem withReplacement {d q : ℕ} (w : Fin d → Fin q → ℚ)
    (S : Finset (Fin d → Fin q)) (b : Fin d → ℚ)
    (pos : ∀ i h, 0 ≤ w i h)
    (rows : ∀ i, (∑ h,w i h) ≤ b i) :
    (∑ f ∈ S, ∏ i, w i (f i)) ≤ ∏ i,b i := by
  calc
    _ ≤ ∑ f : Fin d → Fin q, ∏ i,w i (f i) := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ =>
        prod_nonneg (fun i _ => pos i (f i)))
    _ = ∏ i, ∑ h,w i h := (Fintype.prod_sum w).symm
    _ ≤ _ := prod_le_prod (fun i _ => sum_nonneg (fun h _ => pos i h)) (fun i _ => rows i)

theorem offer {d q : ℕ} (m9 m10 : ℕ) (w : Fin d → Fin q → ℚ)
    (S : Finset (Fin d → Fin q)) (pos : ∀ i h, 0 ≤ w i h)
    (rows : ∀ i, (∑ h,w i h) ≤ (q:ℚ)+3*m9+m10) :
    (∑ f ∈ S, ∏ i, w i (f i)) ≤ ((q:ℚ)+3*m9+m10)^d := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    withReplacement w S (fun _ => (q:ℚ)+3*m9+m10) pos rows

#print axioms withReplacement
#print axioms offer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Historical
