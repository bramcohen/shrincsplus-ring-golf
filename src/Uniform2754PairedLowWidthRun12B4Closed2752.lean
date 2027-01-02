import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B5.result
def raw := trimStage Profile17B7.data 12 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "n`b(Uc1PPaS^t!eA2uK;nEZ}tljiiUO2cXuyG3@D#Y?+?ivQ~&M;Q+;r{coe*hj%P!$0#>*BfTU<8<?YDH:xaT*(>Pi4xNZNY^&ayH|raZK;YMNuG9}v!exHF!dW#btN=wFDZ|A2~uYz4<sq:p&F:r7ax72$wUaIjN=_T&Ea4Bp738!J&4bz!2MLetL{xwKk}JEUTgXP:=xmPrb)&Nwo5IXo4mBFbrP~WOlld3v@BsDsJk=u^wkuJL`UCh0tL~X5S#q`v)l>e8mhdv3~Pt_xDuS6>GM$dY?0t!1DdDS")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(12+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 12 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits2 fits5))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
