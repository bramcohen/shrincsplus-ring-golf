import HeavyOwnerSplit2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

variable (s : Source q) (j e : ℕ) (b : Bool) (l : Timeline)
  (n : Fin 5) (d : Fin n.val → ↥shifts) (x : Core k)

theorem weight (c : ℕ) (K : ℚ) :
    (∑ S ∈ (univ : Finset (Fin q)).powersetCard c, probSet k q S.card * K) =
      ((q.choose c : ℚ) * ((Event.width k - 1 : ℕ) : ℚ)^(q-c) / (Event.width k : ℚ)^q) * K := by
  trans ∑ _S ∈ (univ : Finset (Fin q)).powersetCard c, probSet k q c * K
  · exact sum_congr rfl fun S h => by rw [(mem_powersetCard.mp h).2]
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,probSet]
  ring

theorem bound (K : ℚ)
    (h : (l 0).fromState.2 = 0 → ∀ S : Finset (Fin q), S.card = (l 0).fromState.1.val →
      restricted k x (billAt k s j e b l n d x) S ≤ K) :
    fixedTarget k (trial s k j e b l) (endCount l) n d x ≤ initial k q (l 0).fromState * K := by
  by_cases start : (l 0).fromState.2 = 0
  · rw [split_fixed]
    simp only [initial,if_pos start,Nat.cast_mul,Nat.cast_pow]
    refine le_trans ?_ (weight (q:=q) k (l 0).fromState.1.val K).le
    refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
      (h start S (mem_powersetCard.mp hS).2) ?_
    unfold probSet
    positivity
  rw [tape_eq]
  change avg (billAt k s j e b l n d x) ≤ _
  have z (a : Fin q → Tape k) := outside k s j e b l n d x a (.inr start)
  simp only [initial,if_neg start,zero_mul,avg,z,sum_const_zero,zero_div,le_refl]

end Target.Owners

#print axioms Target.Owners.weight
#print axioms Target.Owners.bound
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
