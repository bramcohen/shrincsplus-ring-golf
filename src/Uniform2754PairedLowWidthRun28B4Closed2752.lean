import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B5.result
def raw := trimStage Profile28B7.data 28 9 4 source
def mask : Nat := (eval% MaskColumns.widthMask "_y@8fDCJ7`A@;~ZQBw7Yh>T_^eD%sU*Vhk4g4{2HQQ94D7dC>2oT&tEKI?vjyr9BI{$4G0`ttAt<ej_gU>=E_|7{D{JANd;hg;aeTg7r@*PLG>c0n<;GfLs&WmaC%JMFE`mm$q-l+5c`xwOc>>p9)~!tCM`swlgjTkx$^r@;kw(!2(DF6V61uik`ajZv$d?e)2VaL^j=+UWq6nW_+QW#IoV;rZO#CN}gq|$s}0{7a`wF%*$fTUgdUuP9(x*2jEiX!lrb}<%GV1+Z1NKA?T2l6d8rnp)=k%F>OPa2MwhNQDTN4pS;<EN8KF3W0E*CWGNX&UTj!Cm7?Y2KUmQm&pQ`E`uyxWz(yqKI4$Z}?pTvE+oeM8L8rfzi<UQ$)-{eb^@DWbA8EvPhdJjW~6;&N$x$VH2F@9T-Tg7U@$5@K7SjWSgoy0ZADF")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(28+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 28 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true := by decide +kernel
#print axioms fits5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true := by decide +kernel
#print axioms fits6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 1 = true := by decide +kernel
#print axioms fits7
theorem fits8 : MaskColumns.fitsSlice mask raw 8 1 = true := by decide +kernel
#print axioms fits8
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 (MaskColumns.appendFits fits6 (MaskColumns.appendFits fits7 fits8)))))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B4
