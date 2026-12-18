import Uniform2754SmallDueCellData
import Uniform2754SmallDueBinomial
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

def fee8 (t : Fin n → Status) (u : ℕ) (i : Fin n) :=
  4096 * (t i).rate u 8 (Cohorts.high 8 (t i))

def tab (u : ℕ) (d : Fin 4) (m : Mask) (r : Fin n → Choice)
    (k : ℕ) (base : Data8) (v : Mask) (p : Data8 × Data8) :=
  if p.1 .count < 26 then max 0 (evalPowers u 8 v 1 k (p.1 .count)
    (p.1 .young) (fun j => max 0 ((dataCell d r (base-p.2) j).bill n d m v (program n d)))) else 0

theorem trueTable (u : ℕ) (v : Mask) (S : Finset (Fin n)) :
    tab u d m r (Cohorts.live T).card (stats d g r T (univ \ Cohorts.live T)) v
      (∑ i ∈ S,unitStats d g r T i) =
    (if S.card < 26 then max 0 (evalPowers u 8 v 1 (Cohorts.live T).card S.card
      (S ∩ layer 8 2 (Bands.Cohorts.Early.shape T)).card (indexedPrice d m g r v S)) else 0) := by
  rw [stat_pair]
  unfold indexedPrice
  simp only [tab,count_eq,young_eq,remain,cell_eq]

theorem billSum (u : ℕ) (bs : List (Band (Data8 × Data8)))
    (h : Split (fee8 T u) (unitStats d g r T) (Cohorts.eligible 8 (Bands.Cohorts.Early.shape T)) bs) :
    total8 T u (indexedPrice d m g r) =
      ∑ v : Mask,binSum bs (tab u d m r (Cohorts.live T).card
        (stats d g r T (univ \ Cohorts.live T)) v) := by
  refine sum_congr rfl fun v _ => ?_
  rw [←collapse h]
  unfold Bands.Cohorts.Early.groupPrice
  exact sum_congr rfl fun S _ => by rw [trueTable];rfl

#print axioms billSum
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
