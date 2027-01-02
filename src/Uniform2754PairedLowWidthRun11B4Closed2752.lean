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
def mask : Nat := eval% MaskColumns.decMask "1++/++'8++'++'8$P)''$$*//)#)*)*#++'9$$Q*'$$##''$9#T#Q$##R..&+.&8%P;$&&%'&%%$(++'*'$$(#&&%&&%%gP$&g(O%9(h&&$(%#(O%%g(i++')''$8+':O(''$*$$((#))*#)#9''$9(R#$#P$$#((#9P#S(O;//)2/))**P:O))*#)**##22#<))**)**R#*#9)*#S*P;*#=.&:%%$&&%O%8(P8$((#P(%($gP9((Q(%((g%%#((iP#R0(l++'*'$9'8$P((O$#$((##**##*#9''$8((O$$##$#9QjQ;(#=&&%90(O%:(##%%((0#9P#%S#((T#R0#=((T?h$&$$hP%(k#$i$$#<g(k$(g;(V#w((%(P%%O0#900#<((T0U("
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
theorem part0 : test raw offers 0 2 = true :=
  MaskColumns.slice_of_fits fits0 (by decide)
#print axioms part0
theorem fits2 : MaskColumns.fitsSlice mask raw 2 3 = true := by decide +kernel
#print axioms fits2
theorem part2 : test raw offers 2 3 = true :=
  MaskColumns.slice_of_fits fits2 (by decide)
#print axioms part2
theorem fits5 : MaskColumns.fitsSlice mask raw 5 4 = true := by decide +kernel
#print axioms fits5
theorem part5 : test raw offers 5 4 = true :=
  MaskColumns.slice_of_fits fits5 (by decide)
#print axioms part5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (MaskColumns.fits_merge (MaskColumns.fits_merge (fits0) fits2) fits5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B4
