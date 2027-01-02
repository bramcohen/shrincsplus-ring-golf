import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B10.result
def raw := trimStage Profile28B9.data 24 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "z+!E1hjO*<`FHd!aMuoAvB48ivUeE%I(M?ryWY3&y8UPdPbVMij<q+MabF^~_ON&abYqJx41WP>)8?4YwB!g*3Iu:C7oygA!HWhaj4{aJZ}BOTpxd~}U%=zePGkNSKWen5H:GDBIbZ)x2b4H*IDfrx&);Zd!n?444fM8kH4I&4NRa}%L$")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem broadOK : wideTest 24 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B9
