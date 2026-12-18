import Uniform2754ChainRadiusProofJointShiftUpperClass
import Uniform2754ChainRadiusProofJointShiftHybrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric




open Paired.RapidRank
local notation "read" => _root_.Alias29.Radix.unpack
def slicedWord (C u b k e l s : ℕ) (i j h : Bool) (t : Fin 4) :=
  let a := kindAt u b
  if e+l ≤ C then
    read (2^512) (read (2^14848)
      (modeClass e l (2^512) (2^14848) (28-e-l) i j h t a) k) s
  else
    read (2^768) (read (2^22272)
      (broadMatrix (widthAt a) (blockAt a) e l (2^768) (2^22272) (28-e-l) i j h t.val) k) s

def slicedBill (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n s : ℕ) (h : Bool) (t : Fin 4) :=
  ∑ e ∈ range (n+1), M (lane q n e) * slicedWord C u b w.k e (n-e) s i j h t

theorem slicedEq (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n s : ℕ) (h : Bool) (t : Fin 4) (hc : C ≤ 8) (hb : b ≤ 7)
    (hp : w.k+n ≤ 28) (hs : s ≤ w.k+n) :
    slicedBill C u b q w i j M n s h t =
      if n ≤ C then bill u b q w i j M n s h t else broadBill u b q w i j M n s h t := by
  unfold slicedBill
  split
  · next hq =>
    refine sum_congr rfl fun e he => congrArg (M (lane q n e) * ·) ?_
    have hl := mem_range.mp he
    simp only [slicedWord,if_pos (show e+(n-e) ≤ C by omega)]
    exact gridRead u b w.k e (n-e) s hb (by omega) (by omega) (by omega) i j h t
  · next hq =>
    refine sum_congr rfl fun e he => congrArg (M (lane q n e) * ·) ?_
    have hl := mem_range.mp he
    simp only [slicedWord,if_neg (show ¬e+(n-e) ≤ C by omega)]
    exact upperRead u b w.k e (n-e) s hb (by omega) (by omega) i j h t
#print axioms slicedEq
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
