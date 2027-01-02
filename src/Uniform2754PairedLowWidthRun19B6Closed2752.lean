import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B7.result
def raw := trimStage Profile28B7.data 19 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "2Le)fqkS)bF4&XiSGRHALRHB2o+HX8TqQ{kQ{!P?Xa6!E;jk7MqIy26@D4c179$&RmiB`qc;5BtplUD4:uFPIflc5_=Z3!}nfQGn14ujEz`VOg~{>Y_p9n$n}?LY2n;XYo193S2F`e=7klpOz(B{gVvxCVFBPXVFyX`a!!Xk;}+FCE`s^:VPVkOOLLW1kFRDh`4u")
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
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (f0) f1) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B6
