import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B5.result
def raw := trimStage Profile17B7.data 15 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/+8''1+:'8++')+'8$//)#/))**++''+'8$P)'8$O'$''$$*#O'$P##''$8#9.8+..&8O&..&8%P'&&%%$++'*'$'$$..&9%%Q$&$%g&&%8$((#P$&i&%((%i++')'9$P:$$''$*'$8#))*#)**##''$''$8Q#P#Q8(#R#$#9$$##(Q//)2/))*)P)Q*P#)**##22##2#9//)8*8#))*#)#*gP8#9O##R**O;..&:%%S%8&&%%&%%$(P$&$%(Q&&%%$Q$%$$g&%(%%(hP(%i%%g(Q++')'8$$P:O''$#'$$##))*#*#9''$$'$$R#$#9'$((R$$##(U;&&%&&%8(P:((%%0$%((g&&$#R%%0%O#Q(#%i%0#<%%l((l..&$h$$.h&$h&&$#%#h$$##$#9&&$$g(i##(jU$(O;(#=&&%%&$(S%(P%%##(#9a0O;((U"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B4
