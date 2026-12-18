import Uniform2754OrdinaryGroupBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Discount
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


def completeRate (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n)) : Strategy (Fin n) :=
  fun m g r => if ∀ i,before (r i) d then V m g r else
    ∑ c : Core k, ∑ a : Fin n → Core k, verifiedSuffix d (routeOf k c) m (routeOf k ∘ a)

theorem ignoreUnused (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n)) :
    maskedExit (Event.width k) d (completeRate k n d V) = maskedExit (Event.width k) d V := by
  funext x i g
  unfold maskedExit
  congr 1
  apply sum_congr rfl
  intro m _
  congr 1
  unfold jointSum
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  have h := pickedBefore a t
  simp only [afterCost,completeRate,if_pos h]

theorem completeNN (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n))
    (nn : ∀ m g r,0 ≤ V m g r) :
    ∀ m g r,0 ≤ completeRate k n d V m g r := by
  intro m g r
  unfold completeRate
  split
  · exact nn m g r
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => verifiedNN ..

theorem unusedBound (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n))
    (c : Core k) (m : Paired.Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (Z : Fin n → Finset (Core k)) (N : Fin n → ℚ) (ne : ∀ j,(Z j).Nonempty)
    (nx : ∀ j,Paired.History (routeOf k) Prod.fst (routeOf k c) (Z j) 8 (N j)
      (afterwards 7 g defer r j)) (bad : ¬∀ i,before (r i) d) :
    (∑ a ∈ Fintype.piFinset Z, verifiedSuffix d (routeOf k c) m (routeOf k ∘ a)) ≤
      (∏ j,N j) * completeRate k n d V m g r := by
  rw [completeRate,if_neg bad]
  have one : 1 ≤ ∏ j,N j := by
    apply Finset.one_le_prod
    intro j _
    have pos : 1 ≤ (Z j).card := card_pos.mpr (ne j)
    exact (show (1:ℚ) ≤ (Z j).card by exact_mod_cast pos).trans
      (Paired.totalHistory (widthOK k) c.1.isLt (nx j))
  refine le_trans ?_ (le_mul_of_one_le_left
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => verifiedNN ..) one)
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => verifiedNN ..) (mem_univ c))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => verifiedNN ..)
#print axioms ignoreUnused
#print axioms unusedBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Discount
