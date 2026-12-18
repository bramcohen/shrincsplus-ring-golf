import Uniform2754ChainRadiusProofJointShiftPool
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
namespace Joint
open Paired.Duty
open MenuDP MenuDP.Shift
set_option maxHeartbeats 2200000
set_option maxRecDepth 38000

def frontMask (d : Fin 4) (m : Mask) : Mask := insert d (Wide.History2754.Witness.suffix m d)

theorem sameFront (m : Mask) (d : Fin 4) :
    requestsAt m d = requestsAt (frontMask d m) d := by
  revert m d
  decide +kernel

theorem sameFees (R n : ℕ) (d : Fin 4) (m : Mask) (f : ℕ) :
    chosenFees R n d m f = chosenFees R n d (frontMask d m) f := by
  have h := sameFront m d
  unfold requestsAt at h
  unfold chosenFees
  split
  · funext b s A p t a D k
    simp only [basicWords,directTable,directRow,dotDigit,integerGroup,initialRows,initialFees,stackFees,h]
  funext b s A p t a D k
  simp only [groupWords,directTableG,directRowG,dotDigitG,integerGroupG,
    groupInitial,initialRows4,initialFees4,stackFees4,h]

def frontKey (d : Fin 4) (inc : Bool) (m : Mask) :=
  ((Partial.due inc d m).card, frontMask d m)

def foldedFees (R n : ℕ) (d : Fin 4) (inc fst : Bool) (W : Mask → ℕ)
    (b s A : ℕ) : OwnerFee :=
  let I := Paired.Duty.selected d inc fst
  fun p t a D k => ∑ x ∈ I.image (frontKey d inc),
    (∑ m ∈ I.filter (fun m => frontKey d inc m = x),W m) *
      chosenFees R n d x.2 x.1 b s A p t a D k

theorem foldFees (R n : ℕ) (d : Fin 4) (inc fst : Bool) (W : Mask → ℕ)
    (b s A : ℕ) :
    (fun p t a D k => ∑ m ∈ Paired.Duty.selected d inc fst,
      W m * chosenFees R n d m (Partial.due inc d m).card b s A p t a D k) =
      foldedFees R n d inc fst W b s A := by
  funext p t a D k
  let I := Paired.Duty.selected d inc fst
  unfold foldedFees
  rw [←sum_fiberwise_of_maps_to (s:=I) (t:=I.image (frontKey d inc)) (g:=frontKey d inc)
    (fun _ h => mem_image_of_mem _ h)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [←(mem_filter.mp hm).2]
  rw [sameFees R n d m]
  rfl

#print axioms foldFees
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
