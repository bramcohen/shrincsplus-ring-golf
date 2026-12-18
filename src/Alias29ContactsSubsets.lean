import Alias29ContactsCloud
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {K H : Type} [Fintype K] [Fintype H] [DecidableEq H]
def chooseMass (p : H → ℚ) (s : Finset H) := (∏ i ∈ s, p i) * ∏ i ∈ univ \ s, (1 - p i)

theorem priceMix (v : ℚ) (c : HitKey) :
    price c 0 (v/6) = v * price c 0 (1/6) + (1-v) := by unfold price;ring

theorem expandHelpers (p : H → ℚ) (c : HitKey) :
    (∏ h : K ⊕ H, price c (centered K H h) (edge K p h)) =
    ∑ s ∈ (univ : Finset H).powerset, chooseMass p s *
      (price c 1 0 ^ Fintype.card K * price c 0 (1/6) ^ s.card) := by
  rewrite [Fintype.prod_sum_type]
  simp only [centered,edge,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ]
  rewrite [prod_congr (s₁:=(univ : Finset H)) rfl (fun i _ => priceMix (p i) c)]
  rewrite [Finset.prod_add (fun i => p i * price c 0 (1/6)) (fun i => 1-p i),mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [chooseMass,prod_mul_distrib,prod_const]
  ring

theorem activeFirst (p : H → ℚ) :
    packedOne (centered K H) (edge K p) = ∑ s ∈ (univ : Finset H).powerset,
      chooseMass p s * firstCond (Fintype.card K) s.card := by
  rewrite [←onePack 0]
  unfold singlePrice firstCond
  simp_rw [onePrice,expandHelpers,mul_sum]
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun i _ => ?_
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun m _ => sum_congr rfl fun s _ => ?_
  ring

theorem activeSecond (p : H → ℚ) :
    packedPair (centered K H) (edge K p) = ∑ s ∈ (univ : Finset H).powerset,
      chooseMass p s * secondCond (Fintype.card K) s.card := by
  rewrite [←pairPack 0]
  unfold pairPrice secondCond
  simp_rw [twoPrice,expandHelpers,mul_sum]
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun i _ => ?_
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun j _ => ?_
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun m _ => ?_
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun n _ => sum_congr rfl fun s _ => ?_
  ring

#print axioms activeFirst
#print axioms activeSecond
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
