import Uniform2754BlockFixed
import Uniform2754BlockCorrection
namespace Uniform2754.Block
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Paths
open BlockCut BlockCut.Correction Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem expand (A : Finset (Fin 4)) :
    clear A = 1 - (A.card:ℚ) + A.card.choose 2 - A.card.choose 3 +
      (if A = univ then 1 else 0) := by
  have e : A = univ ↔ A.card = 4 := by
    rw [← card_eq_iff_eq_univ]; simp
  have h : A.card ≤ 4 := by simpa using card_le_univ A
  have z : clear A = if A.card = 0 then 1 else 0 := by
    by_cases b : A = ∅
    · simp [b,clear]
    · simp [clear,card_eq_zero,b]
  rw [z,if_congr e rfl rfl]
  generalize A.card = n at *
  interval_cases n <;> norm_num [Nat.choose]

theorem corrected (A B : Finset (Fin 4)) (h : A = univ ↔ B = univ) :
    clear B - clear A = delta A B + ((A.card.choose 3:ℚ) - B.card.choose 3) := by
  rw [expand,expand,if_congr h rfl rfl,delta]
  ring

theorem allMiss (P : Fin 4 → Prop) :
    misses univ P = univ ↔ ∀ i ∈ (univ : Finset (Fin 4)), ¬P i := by
  simp [misses,filter_eq_self]

theorem exactThree {H : Type} [Fintype H] (r : H → Run) (w : H → Rank) (t : Rank)
    (few : (fresh r).card < 8) (X : Finset (Fin 4)) :
    let A := misses X (exactAt r (fun h => vec 2 (w h)) (vec 2 t))
    let B := misses X (cutAt r (fun h => vec 2 (w h)) (vec 2 t))
    clear B - clear A = delta A B + ((A.card.choose 3:ℚ) - B.card.choose 3) := by
  apply corrected
  by_cases u : X = univ
  · subst X
    rw [allMiss,allMiss]
    exact noFourthMiddle r w t few
  · have ne : ∀ P : Fin 4 → Prop, misses X P ≠ univ := by
      intro P h
      exact u (eq_univ_of_forall fun i => filter_subset (fun j => ¬P j) X
        (show i ∈ misses X P by rw [h]; exact mem_univ _))
    exact iff_of_false (ne _) (ne _)
#print axioms exactThree
end
end Uniform2754.Block
