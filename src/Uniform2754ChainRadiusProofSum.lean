import Uniform2754ChainRadiusProofReceipt
import Uniform2754ChainRadiusProofSix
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
local notation "K" => Finset.card (Cohorts.live T)

/-- Keep the rank numerator exact until the entire menu is billed. -/
def net (n k total young : ℕ) (v : Mask) (B : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range (n+1), numerator 0 k total young (2^bits k total) v j * B (min j 6)

theorem net_eq (u n k total young : ℕ) (hy : young ≤ total) (v : Mask) (B : ℕ → ℕ) :
    (∑ j ∈ range (n+1),rankPrice u v k total young j * (B (min j 6) : ℚ)) =
      (net n k total young v B:ℚ) / denominator k total young := by
  rw [net,Int.cast_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [widths u 0,price_eq 0 k total young _ v j (enough 0 k total young hy),
    Int.cast_mul,Int.cast_natCast,div_mul_eq_mul_div]

theorem payNet {x : Summary8} (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (small : x.1 .count < 26)
    (u : ℕ) (v : Mask) (scale price E : ℕ) (B : ℕ → ℕ) (valid : 0 < E)
    (menu : ∀ j ≤ 6, menuPrice d m g r v x j * E ≤ (B j : ℚ))
    (cost : net n K (x.1 .count) (x.1 .young) v B * scale ≤
      (price:ℤ) * E * denominator K (x.1 .count) (x.1 .young)) :
    priceRow u d m g r v x * scale ≤ (price:ℚ) := by
  have bound : priceRow u d m g r v x * E ≤
      (net n K (x.1 .count) (x.1 .young) v B:ℚ) / denominator K (x.1 .count) (x.1 .young) := by
    rw [reachedDot _ _ dom hx small,sum_mul,←net_eq u _ _ _ _ (reachedSize dom hx).1]
    apply sum_le_sum
    intro j _
    rw [mul_assoc,menuSix d m g r v x j]
    apply mul_le_mul_of_nonneg_left (menu _ (min_le_right _ _))
    exact (reachedRanks u v dom hx (fun _ => 0)).2 j
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < E)
  rw [mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)) ?_
  have hp : 0 < denominator K (x.1 .count) (x.1 .young) := by
    unfold denominator rankDen
    have : 0 < Fintype.card Target := by rw [Fintype.card_fin];decide
    positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast cost

#print axioms payNet
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
