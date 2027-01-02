import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun27B6.result
def raw := trimStage Profile28B7.data 27 9 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P?/O'+'/82/8))+A)P''O'+8'R'+'T;.3.+.E&'O&8+8)+'9.;&8O&'.&S<V=%%+8/++'8P9P'+')':)/)#)8**++'<P*P$$';$R$'$R$S/82/8))P:)/8)#/)928#2#9//))/)<#)8**P:R*)*9O*S.;&8O&S&O<.O$U=V;%8P%&%R%R$+8)+'9O''R'O*'8$'))*#)*9++'?*'$9P$T$W9(#..&<V8%%&%9P$U&8S%&%?0%$&&%$O%((%:(9h'.mRh$h$8'$#$8(#&.&%&%k#%$$($P8Q%%$#%((##O(($(#8&E%i%g0($%O#%(9&Ok%O(%(9%%(0O#Rg#9O##("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 27
def result := layer 27 raw offers enormous
theorem broadOK : wideTest 27 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 := by decide +kernel
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 1 := by decide +kernel
theorem part5 : test raw offers 5 1 = true := P f5
private theorem f6 : F mask raw 6 1 := by decide +kernel
theorem part6 : test raw offers 6 1 = true := P f6
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (M (f0) f1) f2) f4) f5) f6) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B5
