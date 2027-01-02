import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B5.result
def raw := trimStage Profile28B7.data 18 8 4 source
def mask : Nat := eval% MaskColumns.decMask "11+/+9'P:''++')+'8$//)#/))**++'++'8$P)P$Q9$$#P$'$$*#''$Q##3..+..&8.;R&'&8%%++'*+''$$..&;%P$&%&g&&%&O%$(P$&$%(Pg%((g++')+'8$P'R'8*'$8(//)#)**##++'9$$(''$*'$$##P9(R($#Q$(P9/82/)9O))U#)*)**22##2#9//):**))*#)**gP*U#*#9)*#S..&&.&8%Q:%&&%O%8$..&$P$$&;%%(O%$&$%(Q8$((#P(%((g&%(Oi++')+''$$P:O''$*'$$(())*#)#*##+''$'$8(''$#$($##P8((Q(#$#9$$##(Q..%&8%%$&&P%8(P8$((#P#%($gP9((Q(%((g%%((0#9PkOg;g&$.%%$$P%hOg$#%($##$'(#$#9h$%$$O%%(#$#9iT##(Q$(l&8%&g((O%R#O(g#9%%Tg((%(Pg##(kO;%(T("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem broadOK : wideTest 18 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f1) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B4
