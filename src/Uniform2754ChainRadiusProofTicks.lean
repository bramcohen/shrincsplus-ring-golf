import Uniform2754ChainRadiusProofDot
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

local notation "K" => Finset.card (Cohorts.live T)
local notation "G" => Bands.Cohorts.Early.shape T

/-- Directed rounding may use a different denominator for each coefficient. -/
structure RankReceipt (u : ℕ) (d : Fin 4) (m : Mask) (g : Fin n → Status)
    (r : Fin n → Choice) (v : Mask) (x : Summary8) (scale price : ℕ) where
  A : ℕ → ℕ
  B : ℕ → ℕ
  D : ℕ → ℕ
  E : ℕ → ℕ
  ticks : ℕ → ℕ
  valid : ∀ j ≤ n, 0 < D j ∧ 0 < E j
  rank : ∀ j ≤ n, rankPrice u v (Cohorts.live (afterwards 7 g defer r)).card (x.1 .count) (x.1 .young) j * D j ≤ (A j : ℚ)
  menu : ∀ j ≤ n, menuPrice d m g r v x j * E j ≤ (B j : ℚ)
  cost : ∀ j ≤ n, A j * B j * scale ≤ ticks j * (D j * E j)
  total : (∑ j ∈ range (n+1), ticks j) ≤ price

theorem RankReceipt.pay {u scale price : ℕ} {v : Mask} {x : Summary8}
    (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (small : x.1 .count < 26)
    (a : RankReceipt u d m g r v x scale price) :
    priceRow u d m g r v x * scale ≤ (price : ℚ) := by
  rw [reachedDot u v dom hx small,sum_mul]
  refine le_trans ?_ (Nat.cast_le.mpr a.total)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro j hj
  have jn := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨dpos,epos⟩ := a.valid j jn
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ)<(a.D j : ℚ) * a.E j)
  have mn : 0 ≤ menuPrice d m g r v x j := le_max_left _ _
  have h := mul_le_mul (a.rank j jn) (a.menu j jn)
    (mul_nonneg mn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have pay := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℚ) scale)
  have bound := Nat.cast_le (α:=ℚ) |>.mpr (a.cost j jn)
  simp only [Nat.cast_mul] at bound
  exact le_trans (by convert pay using 1; ring) bound

#print axioms RankReceipt.pay
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
