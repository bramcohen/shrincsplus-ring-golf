import Alias29PinAllMoments
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
def table8 (k h : ℕ) := ∑ m,∑ n,mix8 k h m n
theorem tableEq8 (g : H → Status) :
    endQuote g = reweight8 (count8 g) table8 := by
  rw [extraction8]
  simp only [reweight8,extract8,mixEq8,table8]
theorem countSum8 (g : H → Status) :
    count8 g 0 + count8 g 1 + count8 g 2 = Fintype.card H := by
  have h := sum_fiberwise_of_maps_to
    (show ∀ j ∈ univ,group8 (g j) ∈ univ from fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  simpa [count8,Fin.sum_univ_three] using h
theorem applyTable8 (g : H → Status) (T : ℕ → ℕ → ℚ)
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h) :
    endQuote g ≤ reweight8 (count8 g) T := by
  rw [tableEq8,reweight8,reweight8]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left
  · apply cap
    have := countSum8 g
    simp only [mem_range] at hi hj
    omega
  unfold choose8
  positivity
#print axioms applyTable8

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
