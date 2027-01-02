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
def mask : Nat := eval% MaskColumns.decMask "1++/++'8+;O$O')'8$$//)#/))**++'9$$#P*'$$*#''$'$$(#Q$'#$P$##$#9..&+.&8%P;%&8'O%$(++'*'$8(&;%Q%$&$%(#P8$#8O$(%((O%%(8i++')''$8P9O(''$*'$$(#))*#)#*##''$9((Q#$#(##$$($(#9'O#$Q$(#<//)2/))**P:O))*#)**##22#<)8*)**Q*#*#9V**#W;..&9%%$&&%R(P90(#P(&$$gP9((Q(%((g%%(8iP#S(l++')'$9+''$Q(''$#$($##))##*#9''$9(O$$(#$#9O##jQ;(#=&&%90(T(O%%((0(#8P#%iP(0(R##(i0(O;V?h$&$$((Q%$(#i#$#9$$##(m$R$g;$m(#x(%((P%(O#9g#<%0^(("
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
