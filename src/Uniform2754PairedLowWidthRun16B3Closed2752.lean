import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B4.result
def raw := trimStage Profile17B7.data 16 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "2tA+tB$xpdT%rBR)Z$GNn;h!cu&6ru>_J3Ny$tW9rbS{L1{*g%^;F$5;g;<gUfW=3AJ~0OXM6SZV!37dYB_=EGPw(u@L~9i_)~x(O-ZyP9N4^;zZYa?`;6D^qVl1zirB(wS7eFFUwSxTiH%t{4{%J~@RU7Gls=ajQMgjaM@(T>WIO*GBQ2pNo?jxs`Be*Ls}IrW7")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(16+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 16 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B3
