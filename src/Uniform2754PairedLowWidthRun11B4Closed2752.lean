import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B5.result
def raw := trimStage Profile17B7.data 11 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "3>$l6BBl*vS9^19X3zr&i6lRxlF2;RpUr8u}Gi8?vb-~-{bv5TblX3FiT>_vN`s1-Kl=hVg=yYv+YyVxjqPEMM|8@(<baZv`K)_AG9UgazRA;al3j=<tzDx;NuU2Lhg)F&MNoJRG-7rFg{uxLIqA)R1yvfo~pSo$*ouW{9_gENswK%kZ0nDx4I*zKHwCO^(C%0#VT<-U&u&0q+<cW5~AG;^$(j2F+o=K;83G(L@eIGFT=*hQe(8?P^(XQ|)~k_3lz^+~H19J3GEoi7sNG0)LOOEn_-@hWsK(;OYG>e>_wdxv)Zi{")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(11+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 11 raw enormous = true :=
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
