import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun12B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun12B5.result
def raw := trimStage Profile17B7.data 12 8 4 source
def mask : Nat := eval% MaskColumns.decMask "1++/++'8+;O$O')'8$$//)#/))**++'9$$#P*'$$*#''$'$$(#Q$'#$P$##$#9..&+.&8%P;%&8'O%$(++'*'$8(&;%Q%$&$%(#P8$#8O$(%((O%%(8i++')''$8P9O(''$*'$$(#))*#)#*##''$9((Q#$#(##$$($(#9'O#$Q$(#<//)2/))**P:O))*#)**##22#<)8*)**Q*#*#9V**#W;..&9%%$&&%R(P90(#P(&$$gP9((Q(%((g%%(8iP#S(l++')'$9+''$Q(''$#$($##))##*#9''$9(O$$(#$#9O##jQ;(#=&&%90(T(O%%((0(#8P#%iP(0(R##(i0(O;V?h$&$$((Q%$(#i#$#9$$##(m$R$g;$m(#x(%((P%(O#9g#<%0^(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem broadOK : wideTest 12 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B4
