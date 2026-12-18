import Uniform2754ChainRadiusProofLateExtra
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

namespace LatePair

variable {g3 : Fin 3 → Status} {r3 : Fin 3 → Choice}
local notation "U" => afterwards 7 g3 defer r3

theorem moreAtZero {incoming first : Bool} (h : m ∈ Paired.Duty.selected 0 incoming first)
    (ne : m ≠ {0}) : requestsAt m 0 ≠ [] := by
  intro e
  have hz : (0:Fin 4) ∈ m := (mem_filter.mp (mem_filter.mp h).1).2
  apply ne
  apply Subset.antisymm
  · intro i hi
    apply mem_singleton.mpr
    by_contra diff
    have hm : i ∈ requestsAt m 0 := by
      refine List.mem_filter.mpr ⟨by fin_cases i <;> decide,decide_eq_true ?_⟩
      refine mem_filter.mpr ⟨hi,?_⟩
      change 0 < i.val
      exact Nat.pos_of_ne_zero (fun z => diff (Fin.ext z))
    simp [e] at hm
  exact singleton_subset_iff.mpr hz

def dateZero (g : Fin 3 → Status) (r : Fin 3 → Choice) (m : Mask) :=
  if m={0} then weight3 g r * (1343216174905402685216298061504902100:ℚ) / 2^180 else 0

theorem selectedTotal (u : ℕ) (dom : Paired.History2754Arrival.domain 7 g3)
    (live : 1 ≤ (Cohorts.live U).card) (muted : (mutedSet r3).card = 0)
    {incoming first : Bool} (h : m ∈ Paired.Duty.selected 0 incoming first) :
    total8 U u (radiusPrice 0 m g3 r3) ≤ dateZero g3 r3 m := by
  unfold dateZero
  split
  · rename_i e
    subst m
    exact unmutedTotal u dom live muted
  rename_i ne
  have pair : stats 0 g3 r3 U (univ \ Cohorts.live U) .shared ≤ 2 := by
    rw [shared_stat]
    refine le_trans (card_le_card (filter_subset _ _)) ?_
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  exact (spareTotal u dom (by decide) (by decide) (by rw [muted];decide)
    (moreAtZero h ne) pair).le

#print axioms selectedTotal

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
