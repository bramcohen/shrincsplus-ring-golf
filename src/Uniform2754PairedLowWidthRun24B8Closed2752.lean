import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B9.result
def raw := trimStage Profile28B9.data 24 8 8 source
def mask : Nat := eval% MaskColumns.decMask "+8/++'8P9P'+')'9$//)#)8**++';$P*P$$''$'8$$#O'$'$$*P$9#8..&'.&9P?'O%%$'8*''$8&;%&%P$&%%gO%9g(P$%g(#%%g%((g'8)''$'$P9R$*$9#))*#)**##''$'8$8P#$8##$;#R#$#R##(Q//)2)9*P;*))*#)*8##2#<)8*)*9O*#*#9P8Q**##V;&;%&%X%;(P(&$%$Q;$P(%$$((%;((#O$(%((gO(8i'+'*'8$$';$Q$#$8(#**##*#9''$$'$8($$(#$#9P($(R##(#Q(O;&&%;$V%%0(%$(gO(#%((gO0%8((Pg%(h%0#((#Sk(p$&g$l$8g(#$((##$$##(#9g$$%((O$$##(#9V((ODh9(8U#0%##(#9(0n(9P((g;O"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem broadOK : wideTest 24 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
