import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B7.result
def raw := stage Profile17B7.data 17 8 6 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'+'P9R')'9$//)#/)8*++'+':P)P$$';$$#P$'$$*P$9#8..&+..&8P.&Q9'&&%&$'+'*'8$$&;%&%P$&%%gO%9($(P$%g(#%%h(h++')'9$+':$O''$*P$())*#)**##''$'8$8P#$8(#$;#8P#$(R#<//)2/)9P?#)*922#<);*8O*#**#8P9P**##*#T;.&<%&;%Q%;(P$&O$Q&%9$P$O$(#%%0%%$#Q$(%(hOg(i++')'8$$';$Q$*'$8#*8#*#9''$;($8#$(#8O((T##(#9((O;&&%&%&%%$P90%(%%0$O#(#O%#%((gO0%8#(P(#0i00#(#:0(g;(#o$&%%$l$$h$#%((##$$##(#9g$$%((O$$##(#9$(O;(U?h9(8U#0%##(#9(0n#(R(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B6
