import Uniform2754ChainRadiusProofStack
import Uniform2754SmallDueCanonical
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

def radiusTab (u : ℕ) (d : Fin 4) (m : Mask) (r : Fin n → Choice)
    (k : ℕ) (base : Data8) (v : Mask) (p : Data8 × Data8) :=
  if p.1 .count < 26 then max 0 (evalPowers u 8 v 1 k (p.1 .count)
    (p.1 .young) (fun j => max 0 ((adjust (radiusAt r) (dataCell d r (base-p.2) j)).bill n d m v (program n d)))) else 0

theorem radiusTable (u : ℕ) (v : Mask) (S : Finset (Fin n)) :
    radiusTab u d m r (Cohorts.live T).card (stats d g r T (univ \ Cohorts.live T)) v
      (∑ i ∈ S,unitStats d g r T i) =
    (if S.card < 26 then max 0 (evalPowers u 8 v 1 (Cohorts.live T).card S.card
      (S ∩ layer 8 2 (Bands.Cohorts.Early.shape T)).card (radiusPrice d m g r v S)) else 0) := by
  rw [stat_pair]
  unfold radiusPrice
  simp only [radiusTab,count_eq,young_eq,remain,cell_eq]

theorem radiusSum (u : ℕ) (bs : List (Band (Data8 × Data8)))
    (h : Split (fee8 T u) (unitStats d g r T) (Cohorts.eligible 8 (Bands.Cohorts.Early.shape T)) bs) :
    total8 T u (radiusPrice d m g r) =
      ∑ v : Mask,binSum bs (radiusTab u d m r (Cohorts.live T).card
        (stats d g r T (univ \ Cohorts.live T)) v) := by
  refine sum_congr rfl fun v _ => ?_
  rw [←collapse h]
  unfold Bands.Cohorts.Early.groupPrice
  exact sum_congr rfl fun S _ => by rw [radiusTable];rfl


theorem total8Nonneg (u : ℕ) (V : Price8 n) : 0 ≤ total8 g u V := by
  apply sum_nonneg
  intro v _
  apply sum_nonneg
  intro S _
  apply mul_nonneg
  · exact prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
  split
  · exact le_max_left _ _
  exact le_rfl

def grouped (u : ℕ) (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice) :=
  ∑ v : Mask,binSum (catalogue (tenFrequency d g r)) (radiusTab u d m r
    (Cohorts.live (afterwards 7 g defer r)).card
    (stats d g r (afterwards 7 g defer r) (univ \ Cohorts.live (afterwards 7 g defer r))) v)

theorem totalGrouped (u : ℕ) (h : Paired.History2754Arrival.domain 7 g) :
    total8 T u (radiusPrice d m g r) = grouped u d m g r :=
  radiusSum (r:=r) (m:=m) u _ (canonical (r:=r) u d h)

theorem groupedNonneg (u : ℕ) (h : Paired.History2754Arrival.domain 7 g) :
    0 ≤ grouped u d m g r := by
  rw [←totalGrouped _ h]
  exact total8Nonneg _ _

/-- All hits with 26 or more activations are charged separately. -/
theorem omitted (u k : ℕ) (base : Data8) (v : Mask) (p : Data8 × Data8)
    (big : 26 ≤ p.1 .count) : radiusTab u d m r k base v p = 0 :=
  if_neg (not_lt.mpr big)

#print axioms totalGrouped
#print axioms groupedNonneg
#print axioms omitted
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
