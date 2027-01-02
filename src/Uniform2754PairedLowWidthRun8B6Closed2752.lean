import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B7.result
def raw := trimStage Profile17B7.data 8 8 6 source
def mask : Nat := eval% MaskColumns.decMask "++'.'+''$P+''$O'7)P$#)7#)**##'8$'($P$*$$(##$8($#7'O#$#8$(#;-&&'&&%&$&:%%(O%$%%(h''$#$$((#&%9#R(%(#7%%($#T#(j(#<'7)''$$P$'$'(O$7*$$#7))*#*#8$8($R(#(#8((#;$U>.))1))**#)9*R*#**i>))*8P**#;VG&&%&%&/%(&%9($#%%/$/$iO$#%(R/%(S(#(j/#<((v''$*'$7Q8((#$$(#$(i**#;$$(7Q((#;(nG%%/%/%#(P(/((#7//#;W#<(UMk$(%$R(8P((m>((TMs/#((Q/("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 3 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 3 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits3 : MaskColumns.fitsSlice mask raw 3 6 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 6 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (fits0) fits3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B6
