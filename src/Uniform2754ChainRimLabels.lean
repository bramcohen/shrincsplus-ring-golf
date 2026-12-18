import Uniform2754ChainRimStarts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated


open Bands
variable {g : H → Status} {u : ℕ} {E G : Type} [Fintype E] [Fintype G] [DecidableEq G]

def Clear (g : H → Status) (r : H → Choice) (b : H → Run) :=
  ∀ j ∈ eligibleLate b,¬ BatchData.active g r b j

theorem clearLast (hb : b ∈ Wide.available u 8 (afterwards 7 g defer r)) : Clear g r b := by
  intro j hj ht
  have h : b j = .dark := (mem_filter.mp hj).2
  have on : (afterwards 7 g defer r j).live = true := by
    simpa only [BatchData.active,Wide.plainAfter,h,Status.after,Choice.shape,if_true] using ht
  exact Cohorts.activeLive hb (mem_filter.mpr ⟨mem_univ _,on⟩) h

def pool (h : Clear g r b) : ↥(Assignment.common r b) ↪ darkLabels g r b :=
  ⟨fun n => ⟨n.val,h _ (commonSub r b n.property)⟩,fun _ _ e => Subtype.ext (congrArg (fun x : darkLabels g r b => x.val) e)⟩

def later (h : Clear g r b) (y : Named D E G r b) : G ↪ darkLabels g r b :=
  ⟨fun i => ⟨back r b y i,h _ ((sideRange (commonSub r b) _).mpr ⟨y.2 i,rfl⟩)⟩,
    fun _ _ e => (back r b y).injective (congrArg Subtype.val e)⟩

omit [Fintype D] [Fintype E] in
theorem reached (h : Clear g r b) (B : Finset G)
    (x : Side (D ⊕ E) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)
    (n : ↥(Assignment.common r b)) :
    pool h n ∈ univ.image (later h (Assignment.pack B x)) ↔ ∃ i,x.2.1 i = n := by
  constructor
  · intro hit
    obtain ⟨j,_,hj⟩ := mem_image.mp hit
    have val : nextSide (Assignment.common r b) (eligibleLate b) ((Assignment.pack B x).2 j) = n.val :=
      congrArg Subtype.val hj
    rw [readPack] at val
    split at val
    · rename_i hj'
      have off := (mem_sdiff.mp (x.2.2 ⟨j,hj'⟩).property).2
      change (x.2.2 ⟨j,hj'⟩).val = n.val at val
      exact (off (val.symm ▸ n.property)).elim
    rename_i hj'
    exact ⟨⟨j,mem_compl.mpr hj'⟩,Subtype.ext val⟩
  rintro ⟨i,rfl⟩
  refine mem_image.mpr ⟨i.val,mem_univ _,Subtype.ext ?_⟩
  change nextSide (Assignment.common r b) (eligibleLate b) ((Assignment.pack B x).2 i.val) =
    (x.2.1 i).val
  rw [readPack,dif_neg (mem_compl.mp i.property)]
  rfl

theorem sharedLabels (h : Clear g r b) (B : Finset G)
    (x : Side (D ⊕ E) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)
    (d : D ⊕ E) :
    pool h (x.1 d) ∈ univ.image (later h (Assignment.pack B x)) ↔ d ∈ earlyShared x := by
  rw [reached,earlyShared,mem_filter]
  exact (and_iff_right (mem_univ _)).symm

#print axioms sharedLabels
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
