import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B5.result
def raw := trimStage Profile17B7.data 13 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "6?6#gno`ma}z6_Dw+x60~D(F21snr0!jKhzoQscI$Z>J(^GC;-@Z&L4Eoy2XV5zQ(LBp@6_dZoXtWt$K;UyB)YQJlH53}J}?V63m%XdWx#6t3p_KX{}6Pv8jFAeCtPxPNue~zfrLQCn3L7#~xfYjTf5+zu%pk`ots4Uhw}R9=#dw?EQd;x-<6rn8VWP?kI%mZCXy~rKE-O-iC8Volk>VYOmyN$n0-BzPlz9~>uE?)UiXw+3L|Stn0pQ2%MCkJvy}ay%Z~#tEwve}-oSQ^D%$)Wow")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(13+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 13 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits3 fits6)))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B4
