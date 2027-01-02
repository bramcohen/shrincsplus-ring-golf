import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B10.result
def raw := trimStage Profile28B9.data 26 9 9 source
def mask : Nat := (eval% MaskColumns.widthMask "z*|kN!P;qCgXjKL0d8}wgT2c*rywv<uChx~U~WRY|&Hx6u=p~ux;rbNXdxirqdy)r4hq7Bi@6wT)9w+`f(s}XR^`*mj5)WZcEWXV{#o#R$SYsJ%<UCu)J`WUbMl:gae>tPpa=t)Ox&aL~JfnwAu?RTCC<4u34`r<`1guDABH7AE9jII^4")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem broadOK : wideTest 26 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B9
