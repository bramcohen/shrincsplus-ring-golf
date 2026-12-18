import Uniform2754ChainRadiusProofRank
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

theorem reachedRanks (u : ℕ) (v : Mask) {x : Summary8}
    (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (F : ℕ → ℚ) :
    (evalPowers u 8 v 1 K (x.1 .count) (x.1 .young) F =
      ∑ j ∈ range (n+1), rankPrice u v K (x.1 .count) (x.1 .young) j * F j) ∧
    (∀ j, 0 ≤ rankPrice u v K (x.1 .count) (x.1 .young) j) := by
  obtain ⟨S,h,e⟩ := realize hx (canonical u d dom)
  have eqLive : Cohorts.live G = Cohorts.live T := by
    ext j
    simp [Cohorts.live,Bands.Cohorts.Early.shape]
  rw [←e,stat_pair,←eqLive]
  simp only [count_eq,young_eq]
  exact ⟨expandRanks u v S h F,rankNN u v S h⟩

def menuPrice (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice)
    (v : Mask) (x : Summary8) (j : ℕ) :=
  let t := afterwards 7 g defer r
  let base := stats d g r t (univ \ Cohorts.live t)
  max 0 ((adjust (radiusAt r) (dataCell d r (base-x.2) j)).bill n d m v (program n d))

theorem reachedDot (u : ℕ) (v : Mask) {x : Summary8}
    (dom : Paired.History2754Arrival.domain 7 g)
    (hx : Reached (tenFrequency d g r) ten x) (small : x.1 .count < 26) :
    priceRow u d m g r v x =
      ∑ j ∈ range (n+1), rankPrice u v K (x.1 .count) (x.1 .young) j * menuPrice d m g r v x j := by
  have h := reachedRanks u v dom hx (menuPrice d m g r v x)
  rw [priceRow,radiusTab,if_pos small,←h.1]
  apply max_eq_right
  change 0 ≤ evalPowers u 8 v 1 K (x.1 .count) (x.1 .young) (menuPrice d m g r v x)
  rw [h.1]
  exact sum_nonneg fun j _ => mul_nonneg (h.2 j) (le_max_left _ _)

#print axioms reachedDot
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
