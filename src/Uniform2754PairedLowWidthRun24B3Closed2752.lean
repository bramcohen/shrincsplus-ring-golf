import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B4.result
def raw := trimStage Profile28B7.data 24 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "NHv}xtO2s|}D8tqIa!>uK^jQrjEB`BSu{XdOIOQ`zN%@XK`*:)>QNFC^il}^k~)N0HteoDnNuN92H~h9%9b3!AMzFqR!X{54?QH7BCElh_JMrm4U5Vu`T!yzXg&8WQ#1yna:P#pzy2k9B:_^Gff7m87?Do6mMER2@(K4:WJJz5Kw|+{uJXJ+0GM`s~_eI!")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem broadOK : wideTest 24 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 2 := by decide +kernel
theorem part6 : test raw offers 6 2 = true := P f6
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f2) f4) f6) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B3
