import Alias29PinAllDifference
import Alias29PinAllPolynomial
import Mathlib.Algebra.Polynomial.Coeff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
def noBid8 (r : Run) (R : Ranks H) (j : H) (B : Finset (Fin 8)) :=
  ∀ i ∈ B, let t := 36+i.val
           let d := Paths.ordinary R.2 t
           ¬ d < (r.atSlot i.val).bid d (stripDigits R.1 j t)
theorem emptyBid8 (r : H → Run) (R : Ranks H) (B : Finset (Fin 8)) :
    (∏ j,Masks.ind (noBid8 (r j) R j B)) =
      Masks.ind (B ⊆ univ.filter fun i => ¬paid8 r R i) := by
  have e : (B ⊆ univ.filter fun i => ¬paid8 r R i) ↔ ∀ j,noBid8 (r j) R j B := by
    simp only [subset_iff,mem_filter,mem_univ,true_and,paid8,noBid8,not_exists]
    exact ⟨fun h j i hi => h hi j,fun h i hi j => h j i hi⟩
  rw [e]
  by_cases h : ∀ j,noBid8 (r j) R j B
  · simp [Masks.ind,h]
  rw [Masks.ind,if_neg h]
  obtain ⟨j,hj⟩ := Classical.not_forall.mp h
  apply prod_eq_zero (mem_univ j)
  simp [Masks.ind,hj]
def rate8 (n : ℕ) (B : Finset (Fin 8)) := delta8 (fun d => (polyPrice n d:ℚ)) B.card
theorem signed8 (k : Bundle8 H) (R : Ranks H) :
    (size8 R k:ℚ) = ∑ B : Finset (Fin 8),rate8 (spare k.1 k.2.1 k.2.2).card B *
      ∏ j,Masks.ind (noBid8 (k.2.1 j) R j B) := by
  simp only [sizeEq,emptyBid8]
  simp only [Masks.ind,mul_ite,mul_one,mul_zero,←sum_filter]
  rw [show (univ.filter fun B => B ⊆ univ.filter fun i => ¬paid8 k.2.1 R i) =
      (univ.filter fun i => ¬paid8 k.2.1 R i).powerset by ext; simp]
  exact (transform8 _ (fun d => (polyPrice _ d:ℚ))).symm
#print axioms signed8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
