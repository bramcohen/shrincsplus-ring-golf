import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B10.result
def raw := trimStage Profile28B9.data 18 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "31r;etn55Re2<6e7+7xD<8j6@A2*B{aji3&lWL^3d+ZQmFSw#WE%iPBL*M4``sC4V|rnYa9I}3j1l}@&d3^jAGlZ~!sQw+=sm~}TuKxE$K=Hn4I3gh17bmf{<FPU*g(L2SZ_7U`Jb5#*@4`IaVk}uC>")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem broadOK : wideTest 18 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 7 := by decide +kernel
theorem part2 : test raw offers 2 7 = true := P f2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B9
