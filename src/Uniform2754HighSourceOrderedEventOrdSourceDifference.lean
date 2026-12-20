import Uniform2754HighSourceOrderedEventOrdSourcePremium

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

def factors (a : Fin 4 → Bool → ℚ) (x : Res) := ∏ i, a i (x i)

theorem difference (a : Fin 4 → Bool → ℚ) (x : Res) (d : Fin 4) :
    factors a (paid d x) - factors a x =
      (a d true - a d (x d)) * ∏ i ∈ univ.erase d, a i (x i) := by
  unfold factors
  rw [← mul_prod_erase _ _ (mem_univ d),
      ← mul_prod_erase _ (fun i => a i (x i)) (mem_univ d),sub_mul]
  have h : (∏ i ∈ univ.erase d, a i (paid d x i)) = ∏ i ∈ univ.erase d, a i (x i) := by
    apply prod_congr rfl
    intro i hi
    simp only [paid,if_neg (mem_erase.mp hi).1]
  rw [h]
  simp only [paid,if_true]

theorem factors_complementary (a : Fin 4 → Bool → ℚ) (ha : ∀ i b, 0 ≤ a i b)
    (hm : ∀ i b, a i b ≤ a i true) (v : ℕ → ℚ) (hv : ∀ n, 0 ≤ v n) :
    Complementary (fun x n => factors a x * v n) := by
  intro d e h x n
  rw [← sub_mul,← sub_mul,difference,difference,show paid e x d = x d by simp [paid,h]]
  apply mul_le_mul_of_nonneg_right _ (hv n)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hm _ _))
  apply prod_le_prod (fun i _ => ha i _)
  intro i _
  by_cases hi : i = e
  · simpa only [paid,if_pos hi] using hm i (x i)
  simp [paid,hi]

#print axioms factors_complementary
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
