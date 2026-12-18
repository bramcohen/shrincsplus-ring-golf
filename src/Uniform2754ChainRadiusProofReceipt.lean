import Uniform2754ChainRadiusProofSafe
import Uniform2754ChainRadiusProofAsk
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace RankPacking
open _root_.Alias29.Radix
def bits (k total : ℕ) := 12 + 27*k + 19*total
theorem enough (u k total young : ℕ) (hy : young ≤ total) (x : Masks.Mask) :
    batch u k total young 1 x < 2^bits k total := by
  refine lt_of_le_of_lt (batchBound ..) ?_
  rw [Nat.sub_add_cancel hy,bits,pow_add,pow_add,pow_mul,pow_mul]
  have card : Fintype.card Target = 2025 := by rw [Fintype.card_fin];rfl
  rw [card]
  have hk : 2025 * (65536 * 2025)^k < 2^12 * (2^27)^k := by
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 2025 < 2^12) (by positivity)) ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk (by positivity)) ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

local notation "K" => Finset.card (Cohorts.live T)

theorem reachedSize {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) :
    x.1 .young ≤ x.1 .count ∧ K + x.1 .count ≤ n := by
  obtain ⟨S,h,e⟩ := realize hx (canonical 0 d dom)
  rw [←e,stat_pair]
  simp only [count_eq,young_eq]
  refine ⟨card_le_card inter_subset_left,?_⟩
  have dis : Disjoint (Cohorts.live T) S := by
    refine disjoint_left.mpr fun j l s => ?_
    have off := (eligibleStatus (h s)).1
    exact Bool.false_ne_true (off.symm.trans (mem_filter.mp l).2)
  rw [←card_union_of_disjoint dis]
  simpa using card_le_univ (Cohorts.live T ∪ S)

theorem maxWidth {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (lim : n ≤ 28) :
    bits K (x.1 .count) ≤ 768 := by
  have bound := (reachedSize dom hx).2
  unfold bits
  omega

theorem reachedRank {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (u : ℕ) (v : Mask) (j scale price : ℕ)
    (ok : numerator 0 K (x.1 .count) (x.1 .young) (2^bits K (x.1 .count)) v j * scale ≤
      (price:ℤ) * denominator K (x.1 .count) (x.1 .young)) :
    rankPrice u v K (x.1 .count) (x.1 .young) j * scale ≤ (price:ℚ) := by
  rw [widths u 0]
  exact payRank _ _ _ _ _ _ _ _ _ (enough _ _ _ _ (reachedSize dom hx).1) ok

theorem receipt {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (u : ℕ) (v : Mask) (scale price : ℕ)
    (A B D E ticks : ℕ → ℕ)
    (valid : ∀ j ≤ n, 0 < D j ∧ 0 < E j)
    (rank : ∀ j ≤ n, numerator 0 K (x.1 .count) (x.1 .young) (2^bits K (x.1 .count)) v j * D j ≤
      (A j:ℤ) * denominator K (x.1 .count) (x.1 .young))
    (menu : ∀ j ≤ n, menuPrice d m g r v x j * E j ≤ (B j : ℚ))
    (cost : ∀ j ≤ n, A j * B j * scale ≤ ticks j * (D j * E j))
    (total : (∑ j ∈ range (n+1), ticks j) ≤ price) :
    Nonempty (RankReceipt u d m g r v x scale price) :=
  ⟨⟨A,B,D,E,ticks,valid,fun j hj => reachedRank dom hx u v j _ _ (rank j hj),menu,cost,total⟩⟩

#print axioms receipt
#print axioms reachedRank
#print axioms maxWidth
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
