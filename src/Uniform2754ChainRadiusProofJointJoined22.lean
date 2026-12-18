import Uniform2754ChainRadiusProofJointPacked22Small
import Uniform2754ChainRadiusProofJointPacked22Big
import Uniform2754ChainRadiusProofJointFront22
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
open MenuDP.BatchMenu.Scalar.Direct
open Bands.Cohorts.ChainRim.Adjusted.Tight
open _root_.Uniform2754.Small.Packed
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 120000

theorem frontRead22 (big : Bool) (count x h : ℕ) (hx : x ≤ 8) (hh : h ≤ x) :
    initialRows 22 0 count ({0} : Mask) big x 0 h = front22 x h := by
  have ints : ∀ x h : Fin 9, h.val ≤ x.val →
      limb (BatchMenu.radix x.val) (WarmMini.Pilot22.expected x.val) h.val =
        front22 x.val h.val := by decide +kernel
  refine Eq.trans ?_ (ints ⟨x,by omega⟩ ⟨h,by omega⟩ hh)
  cases big
  · exact Pilot22Small.allRows _ _ _ hx hh
  exact Pilot22Big.allRows _ _ _ hx hh

def fastGroup22 (lim : ℕ) (v : Mask) (D j a : ℕ) :=
  ∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range 23,
    sparseCell 22 D j a r B front22
      (fun e i => finalRows 22 (lateClass v lim) v B.high e a i)

theorem groupRead22 (lim : ℕ) (v : Mask) (D j a : ℕ) (hD : D ≤ 8) :
    integerGroup 22 0 8 lim {0} v D j a = fastGroup22 lim v D j a := by
  simp only [integerGroup,fastGroup22,sparseCell,loopEq]
  refine sum_congr rfl fun B _ => sum_congr rfl fun r _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  split
  · rw [frontRead22 _ _ _ _ (by omega) (by omega)]
  rfl

theorem reduced22 {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq22)
    (hl : ({0} : Mask) ∈ Bands.first 0)
    (pay : ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p →
      directTable (2^500) 22 0 {0} 8 8 0 p 0 true D 0 * 2^320 ≤
        _root_.RadiusMini.R22.weight (29*D+p) * common (2^500) 22) :
    histTotal 22 16 0 {0} freq22 8 0 ≤ (_root_.RadiusMini.R22.answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  apply numeric22 ok hl (tableDefault 22 0 {0} 8 0 8 0)
  intro p hp D hD
  by_cases h : D ≤ 1
  · rw [free22 _ _ _ h,zero_mul];exact Nat.zero_le _
  exact pay p (by omega) D (by omega) hD

#print axioms frontRead22
#print axioms reduced22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
