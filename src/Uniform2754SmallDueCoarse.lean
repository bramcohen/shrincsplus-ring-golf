import Uniform2754SmallDueSumData
import Uniform2754SmallDuePartition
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
abbrev Histogram := List (Band (Data8 × Data8))
def entryCost (i : Fin 3) (d : Fin 4) (m : Mask) (g : Fin n → Status)
    (r : Fin n → Choice) (bs : Histogram) :=
  ∑ v : Mask,binSum bs (tab (Event.width i) d m r (Cohorts.live (afterwards 7 g defer r)).card
    (stats d g r (afterwards 7 g defer r) (univ \ Cohorts.live (afterwards 7 g defer r))) v)

def Represents (i : Fin 3) (d : Fin 4) (g : Fin n → Status) (r : Fin n → Choice)
    (bs : Histogram) :=
  Split (fee8 (afterwards 7 g defer r) (Event.width i)) (unitStats d g r (afterwards 7 g defer r)) (Cohorts.eligible 8 (Bands.Cohorts.Early.shape (afterwards 7 g defer r))) bs

private theorem shortSplit {I V : Type} [DecidableEq I] [AddCommMonoid V]
    (w : I → ℚ) (z : I → V) (S : Finset I) :
    ∃ bs,Split w z S bs ∧ bs.length ≤ S.card := by
  obtain ⟨bs,h,l⟩ := splitExists w z S
  exact ⟨bs,h,l.trans card_image_le⟩

theorem representative (i : Fin 3) (d : Fin 4) (g : Fin n → Status) (r : Fin n → Choice) :
    ∃ bs : Histogram, Represents i d g r bs ∧ bs.length ≤ n ∧
      ∀ m : Mask,priceAt i d g m r = entryCost i d m g r bs := by
  obtain ⟨bs,h,l⟩ := shortSplit (fee8 (afterwards 7 g defer r) (Event.width i)) (unitStats d g r (afterwards 7 g defer r))
    (Cohorts.eligible 8 (Bands.Cohorts.Early.shape (afterwards 7 g defer r)))
  refine ⟨bs,h,l.trans ?_,fun _ => billSum _ _ h⟩
  exact (card_le_univ _).trans (Fintype.card_fin n).le

theorem compressedBounds {p : Paired.Pick (Fin n)} {incoming first : Bool} {F : Stack}
    (pos : ∀ m ∈ Paired.Duty.selected d incoming first,∀ a s, 0 ≤ F m a s)
    (cost : ∀ m ∈ Paired.Duty.selected d incoming first,∀ x : Bits 4,
      let l := Partial.due incoming d m
      ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      ∀ bs,Represents i d g (Paired.picked y) bs → bs.length ≤ n →
        entryCost i d m g (Paired.picked y) bs ≤
          F m (Paired.tagOf l (Paired.picked y)) (Paired.stays (Paired.picked y))) :
    Bounds i d g p incoming first F := by
  intro m hm
  refine ⟨pos m hm,?_⟩
  intro x l a y eq small
  obtain ⟨bs,h,len,price⟩ := representative i d g (Paired.picked y)
  exact (price m).le.trans (cost m hm x a y eq small bs h len)
#print axioms compressedBounds
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
