import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B5.result
def raw := trimStage Profile17B7.data 15 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/+8''1+:'8++')+'8$//)#/))**++''+'8$P)'8$O'$''$$*#O'$P##''$8#9.8+..&8O&..&8%P'&&%%$++'*'$'$$..&9%%Q$&$%g&&%8$((#P$&i&%((%i++')'9$P:$$''$*'$8#))*#)**##''$''$8Q#P#Q8(#R#$#9$$##(Q//)2/))*)P)Q*P#)**##22##2#9//)8*8#))*#)#*gP8#9O##R**O;..&:%%S%8&&%%&%%$(P$&$%(Q&&%%$Q$%$$g&%(%%(hP(%i%%g(Q++')'8$$P:O''$#'$$##))*#*#9''$$'$$R#$#9'$((R$$##(U;&&%&&%8(P:((%%0$%((g&&$#R%%0%O#Q(#%i%0#<%%l((l..&$h$$.h&$h&&$#%#h$$##$#9&&$$g(i##(jU$(O;(#=&&%%&$(S%(P%%##(#9a0O;((U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(15+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 15 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 1 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 2 = true := by decide +kernel
#print axioms fits1
theorem part1 : test raw offers 1 2 = true :=
  MaskColumns.slice_of_fits fits1 (by decide)
#print axioms part1
theorem fits3 : MaskColumns.fitsSlice mask raw 3 3 = true := by decide +kernel
#print axioms fits3
theorem part3 : test raw offers 3 3 = true :=
  MaskColumns.slice_of_fits fits3 (by decide)
#print axioms part3
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits1) fits3) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
