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
def mask : Nat := eval% MaskColumns.decMask "11+/++'8+;R')'8$$//)#/))**++':$$P*'$O#''$'O$#Q$'*T$#9..&+.&8%P;O&&'O%g++'*'$9.&:%$(&8$&$%(P%8$(gP$%(P%%(8i++')'8$$P9$8''$*'$$(#))*#)#*##''$''$$(Q#$($#O$($O#R#$#9$$#<//)2/))**P)R)8#)**##22#</))*)**O))*#*#9P8R*##R*P;..&9%%$&;R%:(#P(&$$gP90(Q(%((g%%($0(hP#%i%0l++')'8$$+'9$9''$#'($##))##*#9''$9(P$(#$#9$P(S#T(l&&%:(T0O%%((%(#8P#%iP%0(S#(i00#<%(T(#=..%$&$g(j$$#i#%#9$$##(l(%S#k%(l(U?&&%8((Q((O#i##(iQ;V((U"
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B4
