import Uniform2754SmallDueCoarse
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
local notation "E" => Cohorts.eligible 8 (Bands.Cohorts.Early.shape T)
variable {j : Fin n}

theorem eligibleStatus (h : j ∈ E) :
    (T j).live = false ∧ r j = .plain .dark := by
  have exclude : (Bands.Cohorts.Early.shape T j).live = false ∧
      (∀ i a m,Bands.Cohorts.Early.shape T j ≠ .released 7 i a m) := by
    rcases mem_union.mp h with l|l
    · obtain ⟨i,a,m,e⟩ := (mem_filter.mp (show j ∈ released 6 (Bands.Cohorts.Early.shape T)
        from by simpa [layer] using l)).2
      simp [e,Status.live]
    rcases mem_union.mp l with l|l
    · obtain ⟨i,a,m,e⟩ := (mem_filter.mp (show j ∈ released 5 (Bands.Cohorts.Early.shape T)
        from by simpa [layer] using l)).2
      simp [e,Status.live]
    have old := (mem_sdiff.mp l).2
    simp [Cohorts.live,layer,released] at old
    exact ⟨old.1,fun i a m => by cases m; exact (old.2.1 i a).1; exact (old.2.1 i a).2⟩
  have off : (T j).live = false := by simpa [Early.shape] using exclude.1
  refine ⟨off,?_⟩
  have e : (r j).shape = .dark := by
    by_contra ne
    unfold afterwards Status.after at off
    rw [if_neg ne] at off
    split at off
    · contradiction
    rename_i p
    have u := exclude.2 ((r j).shape.finalBit-1) (r j).radius (defer r j)
    apply u
    simp [Early.shape,Early.gateAt,afterwards,Status.after,ne,p]
  cases z : r j <;> simp [z,Choice.shape] at e ⊢
  exact e

theorem singleKey (h : j ∈ E) :
    unitStats d g r T j = (raw d g r T j,raw d g r T j) := by
  have off := (eligibleStatus h).1
  simp [unitStats,Cohorts.live,off]

theorem commonEntry (h : j ∈ E) :
    raw d g r T j .shared = 1 := by
  simp [raw,(eligibleStatus h).2]

#print axioms singleKey
#print axioms commonEntry
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
