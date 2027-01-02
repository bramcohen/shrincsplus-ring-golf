import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B4.result
def raw := trimStage Profile28B7.data 21 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "C<waa^|t$+<G5eoSL_LQx21E%hQC5tL7*UZ#HY;@@twlO8F=Sg0Ed?frjWK<z~8s*G|ApML$S4qA;5OpfW*Js#H9h5OL*lfkJo#0Ht?{e`XfWMWhe_0|)?1cPqeISMSbuokDm^Js@6D7M>s1JI0t|q~0h+rmwKY6F>)1@z=V0i!Ml0tj@L$V;>p|7WG&GmqT9kUW5V+nUo#>vdrMn?SQF3")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f2) f4) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B3
