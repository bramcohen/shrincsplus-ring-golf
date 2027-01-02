import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B5.result
def raw := trimStage Profile17B7.data 13 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/++'8+;R')'8$$//)#/))**++':$$P*'$O#''$'O$#Q$'*T$#9..&+.&8%P;O&&'O%g++'*'$9.&:%$(&8$&$%(P%8$(gP$%(P%%(8i++')'8$$P9$8''$*'$$(#))*#)#*##''$''$$(Q#$($#O$($O#R#$#9$$#<//)2/))**P)R)8#)**##22#</))*)**O))*#*#9P8R*##R*P;..&9%%$&;R%:(#P(&$$gP90(Q(%((g%%($0(hP#%i%0l++')'8$$+'9$9''$#'($##))##*#9''$9(P$(#$#9$P(S#T(l&&%:(T0O%%((%(#8P#%iP%0(S#(i00#<%(T(#=..%$&$g(j$$#i#%#9$$##(l(%S#k%(l(U?&&%8((Q((O#i##(iQ;V((U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 3 := by decide +kernel
theorem part3 : test raw offers 3 3 = true := P f3
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B4
