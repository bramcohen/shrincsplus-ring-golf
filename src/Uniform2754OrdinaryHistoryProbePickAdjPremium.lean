import Uniform2754OrdinaryHistoryProbePickAdjReleaseBound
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

theorem singleBoost (sub : T ⊆ S) (few : T.card ≤ 1) (d : ℕ) :
    (∑ x ∈ powersetCard d S,2^(x∩T).card) ≤ S.card.choose d + marked S.card d := by
  have eq (x : Finset N) : 2^(x∩T).card = 1+(x∩T).card := by
    have small : (x∩T).card ≤ 1 := (card_le_card inter_subset_right).trans few
    generalize (x∩T).card = n at *
    interval_cases n <;> decide
  simp_rw [eq]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  have p := (allHits sub d).trans (Nat.mul_le_mul_right _ few)
  rw [one_mul] at p
  exact Nat.add_le_add (Nat.le_refl _) p

def agePrice (n d : ℕ) : ℚ :=
  ((n.choose d:ℚ) + (marked n d:ℚ))*2^d

theorem onePremium (sub : T ⊆ S) (few : T.card ≤ 1) (d : ℕ)
    {w : N → ℚ} (low : ∀ j ∈ S,0 ≤ w j)
    (ordinary : ∀ j ∈ S,j ∉ T → w j ≤ 2) (paid : ∀ j ∈ T,w j ≤ 4) :
    (∑ x ∈ powersetCard d S,∏ j ∈ x,w j) ≤ agePrice S.card d := by
  have each (x : Finset N) (hx : x ∈ powersetCard d S) :
      (∏ j ∈ x,w j) ≤ 2^(x∩T).card * (2:ℚ)^d := by
    obtain ⟨sx,cx⟩ := mem_powersetCard.mp hx
    have e : x.filter (· ∈ T) = x∩T := by ext; simp
    calc
      _ ≤ ∏ j ∈ x,(if j ∈ T then (2:ℚ) else 1)*2 := by
        refine prod_le_prod (fun j hj => low j (sx hj)) ?_
        intro j hj
        split
        · exact (paid j ‹_›).trans (by norm_num)
        simpa only [one_mul] using ordinary j (sx hj) ‹_›
      _ = _ := by rw [prod_mul_distrib,←prod_filter,e,prod_const,prod_const,cx]
  refine (sum_le_sum each).trans ?_
  rw [←sum_mul,agePrice]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast singleBoost sub few d) (by positivity)

#print axioms onePremium
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
