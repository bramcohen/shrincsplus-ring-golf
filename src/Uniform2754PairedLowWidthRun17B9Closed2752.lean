import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B10.result
def raw := stage Profile17B9.data 17 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "5>6|!8DjIjQny!$@Dw{@QP%E3Xc46da|u!^<%d7_jY(#B8HXD~Dyq7E4LQ1bm#W}&W{BeWx?FJHo<%pz9ppoaDP8E$iYI%0Y4uW2Cl*2R*@I5TIpd_t8bA$FLE)?9P#m7K}Fe@")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem broadOK : wideTest 17 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B9
