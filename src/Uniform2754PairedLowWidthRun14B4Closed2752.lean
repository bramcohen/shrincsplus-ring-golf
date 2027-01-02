import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B5.result
def raw := trimStage Profile17B7.data 14 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/++'81+:P++')+'8$//)#/))**++';$P)'$'$*''$'O$##+O$R'P$#9..&+.&9P.Q%P'&&%$$++'*'$'O.&:%%Q$&$%((&&%8$((#P$%(h&%((j++')'8$$P9$8''$*'$8#))*#)**##''$''$8Q#'($#O$($$(#P'(#$#9$$#<//)2/))**P)R)O#)**##22#</)9**O))*#*#9P8R*##R*P;..&:%%.&:%8&&%%&%%(#P(&$S:R$%($g%%(Ph&O#%i%%g(Q++')'8$$P8$9''$#P##))*#*#9''$$'$$Q(#$#9'$((R$$##(R(O;&&%%&%%$(Q80(#%%((%(#8&&$#%#(O%%0%%(#Qg%i%0#<%%T(#=..%$&$%(jO$Q(#%#(g$$##(#9&%$(l##(j$l((u&&%%&((Q0(%(#8%%##(#c0(O;("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem broadOK : wideTest 14 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B4
