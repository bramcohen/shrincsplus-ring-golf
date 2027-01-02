import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B5.result
def raw := trimStage Profile28B7.data 19 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/+9'P:''++')+'9/8#/)9++'++'9P)P$$P9$$#P$'$'**''$P$##33.+..&8.;R&'&9%++'*+''$$..&;%P'Pg&&%&&%%$(.&&$&$%((&&%$%i++')+'8$P'R'O)''$8//)#)**##++'9$8+''*'$$((''$9(##P('($Q(($#9/82/)9P)T)#)*)**22##2#9//):**))*#)**##P*U#*#9O#S..&&.&9Q:%&:%8$..&$P$O&:%%$&&%$&%%((P9((#P$%($g&%((%i+1')+''$'++''Q$'O*'$$($))*#)#*##++'8$9''$#'($##P8((Q(#$#9$$#S..&9%8.&%O%9&O90(#P(%($gP90(Q(%((g%%((0(#R#%iOg(l$.%&$$P%hOg$(&($##''(#$#9.h&$$Og(#%#9&h$Qg##(Q$$O;&g%&%%((&&%U((%#9P#U(%(P%%##(iZ;(("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem broadOK : wideTest 19 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 2 := by decide +kernel
theorem part6 : test raw offers 6 2 = true := P f6
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (f0) f1) f2) f4) f6) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B4
