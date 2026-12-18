import Uniform2754SmallDueData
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
def dataCell (d : Fin 4) (r : Fin n → Choice) (u : Data8) (j : ℕ) : Cell :=
  let a := n-j-u .count + u .age
  let on := n-u .count
  let cs := keys.map fun k => Assignment.Block.mk (u (.kind k)) k.1 k.2
  let ctx : Context := ⟨n,u .shared,u .count-u .shared,n-j,a,j,4,cs⟩
  ⟨ctx,if on ≤ 5 then on else min n (blockLimit on),
    ∑ x,withheld d (r x),fun i => laterDue n (Ordinary2754.cap n) i r⟩

theorem cell_eq (d : Fin 4) (g : Fin n → Status) (r : Fin n → Choice)
    (L : Finset (Fin n)) (j : ℕ) :
    indexedCell d g r L j = dataCell d r (stats d g r (afterwards 7 g defer r) L) j := by
  have sub : sharedSet r L ⊆ L := filter_subset _ _
  unfold indexedCell dataCell blockList classes
  simp only [count_eq,age_stat,shared_stat,kind_stat,card_sdiff_of_subset sub]

def unitStats (d : Fin 4) (g : Fin n → Status) (r : Fin n → Choice)
    (t : Fin n → Status) (i : Fin n) : Data8 × Data8 :=
  (raw d g r t i, if i ∈ Cohorts.live t then 0 else raw d g r t i)

theorem stat_pair (t : Fin n → Status) (S : Finset (Fin n)) :
    (∑ i ∈ S,unitStats d g r t i) =
      (stats d g r t S,stats d g r t (S \ Cohorts.live t)) := by
  apply Prod.ext
  · simp [unitStats,stats,Prod.fst_sum]
  simp only [unitStats,stats,Prod.snd_sum]
  rw [show S \ Cohorts.live t = S.filter (fun i => i ∉ Cohorts.live t) by ext; simp,sum_filter]
  simp [ite_not]

theorem remain (t : Fin n → Status) (S : Finset (Fin n)) :
    stats d g r t (univ \ Cohorts.live t) - stats d g r t (S \ Cohorts.live t) =
      stats d g r t (lateSet t S) := by
  have sub : S \ Cohorts.live t ⊆ univ \ Cohorts.live t := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have e : (univ \ Cohorts.live t) \ (S \ Cohorts.live t) = lateSet t S := by
    ext j
    simp only [lateSet,mem_union,mem_sdiff,mem_univ]
    tauto
  funext l
  simp only [Pi.sub_apply,statsAt]
  have h := sum_sdiff sub (f:=fun i => raw d g r t i l)
  rw [e] at h
  omega
#print axioms cell_eq
#print axioms stat_pair
#print axioms remain
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
