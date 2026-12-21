import Uniform2754LightBroad
import Uniform2754LightModeMatrix
import Uniform2754ChainRadiusProofJointShiftBroadKernel
import Uniform2754ChainRadiusProofJointShiftHybridWord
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


/-- UNTESTED.  The heavy `baseSum` is the light one. -/
theorem baseSum_light (f : ℕ → ℕ) (T L : ℕ) :
    baseSum f T L = _root_.Uniform2754.LightMode.baseSumN f T L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [baseSum, _root_.Uniform2754.LightMode.baseSumN, ih]

/-- UNTESTED.  The heavy broad quote is the light one. -/
theorem broadQuote_light (u b : ℕ) (n : Bool → ℕ) (R T L : ℕ) (i seen a c r out : Bool) (tag : ℕ) :
    broadQuote u b n R T L i seen a c r out tag =
      _root_.Uniform2754.LightMode.broadQuoteN u b n R T L i seen a c r out tag := by
  unfold broadQuote _root_.Uniform2754.LightMode.broadQuoteN
  simp only [baseSum_light]
  rfl

/-- UNTESTED.  The heavy broad matrix is the light one. -/
theorem broadMatrix_light (u b e l R T L : ℕ) (i seen out : Bool) (tag : ℕ) :
    broadMatrix u b e l R T L i seen out tag =
      _root_.Uniform2754.LightMode.broadMatrixN u b e l R T L i seen out tag := by
  unfold broadMatrix _root_.Uniform2754.LightMode.broadMatrixN
  simp only [broadQuote_light]

/-- UNTESTED.  The sliced word, which feeds the packed cost, in light form: the hybrid cut `e + l <= C` reads
the light matrix with modulus `2^512`, and the rest reads the light broad matrix with modulus `2^768`. -/
theorem slicedWord_light (C u b k e l s : ℕ) (i j h : Bool) (t : Fin 4) :
    slicedWord C u b k e l s i j h t =
      if e+l ≤ C then
        _root_.Alias29.Radix.unpack (2^512) (_root_.Alias29.Radix.unpack (2^14848)
          (_root_.Uniform2754.LightMode.modeMatrixN (widthAt (kindAt u b)) (blockAt (kindAt u b)) e l
            (2^512) (2^14848) (28-e-l) i j h t.val) k) s
      else
        _root_.Alias29.Radix.unpack (2^768) (_root_.Alias29.Radix.unpack (2^22272)
          (_root_.Uniform2754.LightMode.broadMatrixN (widthAt (kindAt u b)) (blockAt (kindAt u b)) e l
            (2^768) (2^22272) (28-e-l) i j h t.val) k) s := by
  unfold slicedWord
  dsimp only
  split
  · rw [modeClass_light]
  · rw [broadMatrix_light]

#print axioms baseSum_light
#print axioms broadQuote_light
#print axioms broadMatrix_light
#print axioms slicedWord_light
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
