import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B5.result
def raw := trimStage Profile17B7.data 10 8 4 source
def mask : Nat := eval% MaskColumns.decMask "0++.++''$++'++'S)''$$#..)#)*)*#++'8$$Q*'$$##''$8#R*$#Q$#;--&'&8$P8%%$&&%'&%%h'7*'$$(#&&%&%7hP$&j&%($%(iO$(%j%%m++')''$$(':O#O$*$$(##))*#*#8''$8(R#$#8$$#((T#S(m..)1)7**P8*7))*#)**h11#;))**)**Q##*j)*T*P:*#<&:%%(O%O%%$Q$%$(hP#%(Q%8$#Q((%j%/#(#R%h(Q(n++'*'$7(''$$P(#P#$#i**##*#8''$7(P$$##(jQ:$(To&&%8((#%%/O/#7O#((#R(#T#(U;(#^>i$%$$T((j(#k$$#;i#k((vG&%((%(P%%#((#8((#;V/("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(10+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 10 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 2 = true := by decide +kernel
#print axioms fits0
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 4 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 4 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem part6 : test raw offers 6 3 = true :=
  MaskColumns.slice_of_fits fits6 (by decide)
#print axioms part6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
