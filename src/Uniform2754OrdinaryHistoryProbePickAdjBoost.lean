import Uniform2754OrdinaryHistoryProbePickAdjMarked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T : Finset N}

theorem tripleBoost (sub : T ⊆ S) (few : T.card ≤ 3) (d : ℕ) :
    (∑ x ∈ powersetCard d S,2^(x∩T).card) ≤ S.card.choose d + 7 * marked S.card d := by
  have bound (x : Finset N) : 3 * 2^(x∩T).card ≤ 3 + 7 * (x∩T).card := by
    have small : (x∩T).card ≤ 3 := (card_le_card inter_subset_right).trans few
    generalize (x∩T).card = n at *
    interval_cases n <;> decide
  have h := sum_le_sum (s:=powersetCard d S) (fun x _ => bound x)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,←mul_sum] at h
  simp only [Nat.cast_id] at h
  have p := (allHits sub d).trans (Nat.mul_le_mul_right _ few)
  omega

theorem upperBoost (sub : T ⊆ S) (few : T.card ≤ 3) (d : ℕ)
    (v : Finset N → ℚ) (f : ℚ) (nn : 0 ≤ f)
    (upper : ∀ x ∈ powersetCard d S,v x ≤ (2:ℚ)^(x∩T).card * f) :
    (∑ x ∈ powersetCard d S,v x) ≤
      ((S.card.choose d:ℚ) + 7*(marked S.card d:ℚ))*f := by
  refine (sum_le_sum upper).trans ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tripleBoost sub few d) nn

#print axioms upperBoost
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
