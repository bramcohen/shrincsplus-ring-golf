import Uniform2754ChainRadiusProofJointShiftReady
import Uniform2754ChainRadiusProofJointOwnerUnmuted
import Uniform2754ChainRadiusProofJointOwnerBookMenu
import Uniform2754ChainWarmProofPrune
import Uniform2754ChainRimBooks
import Uniform2754ChainRadiusProofJointMonotoneCore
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
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight

open MenuDP.Shift
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 1200000


def groupInitial (f n : ℕ) (d : Fin 4) (count : ℕ) (m : Mask)
    (big : Bool) (l s j : ℕ) : ℕ :=
  (range (min f (count-f)+1)).sup (fun t => initialRows4 (f+t) n d count m big l s j)

def groupRaw (f : ℕ) : Raw where
  F := fun q d count m big l j => (groupInitial f q d count m big l 0 j : ℚ) / MenuDP.factor l 0
  G := (actualRaw4 f).G

theorem groupFront (f μ q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (b : Region) (r : ℕ)
    (lo : f ≤ μ) (hi : μ ≤ 2*f) (lim : μ ≤ count) :
    PackedRow.Bounds q (input4 μ q d count m) (earlyPart (PackedRow.shell q) b q r)
      ((groupRaw f).expand.P q d count m b r) := by
  have x : earlyPart (PackedRow.shell q) b q r = fun x => leftFeature b q r (rawFirst q b.high x) :=
    funext (leftExact b q r)
  rw [x]
  unfold input4
  refine boundFeature (earlyFinite ..) _ _ _ _ _ ?_
  intro l hl j hj
  change |input4 μ q d count m (fun x => rawFirst q b.high x l j)| ≤ _
  rw [earlyEq4]
  apply (le_div_iff₀ (factorOk l 0)).mpr
  have h : |earlyRow4 μ q d count m b.high l 0 j| * MenuDP.factor l 0 ≤
      (initialRows4 μ q d count m b.high l 0 j : ℚ) := by
    simpa only [pow_zero,mul_one] using initialOk4 μ q d count m b.high l hl 0 j
  apply h.trans
  apply Nat.cast_le.mpr
  have valid : μ-f ∈ range (min f (count-f)+1) := mem_range.mpr (by omega)
  have cmp := Finset.le_sup (f:=fun t => initialRows4 (f+t) q d count m b.high l 0 j) valid
  rw [Nat.add_sub_of_le lo] at cmp
  exact cmp

#print axioms groupFront
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
