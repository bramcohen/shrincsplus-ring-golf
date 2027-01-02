import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B8.result
def raw := trimStage Profile28B7.data 24 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "3~OW+JaS>Db`XbpS$tJo;6=iPoPNC;s4g~em_)@ynT0op;glY92=MnB%r_1a)rO~P$8qrHZgwh&02xR$ql@E@_FP<&kQ{%XbJ$=:F${;lmIz<*A>l@?^mx+@Z:D;G:Mn$n2I&KkLzR<zR~2R9|FqmGJI8<Fv5ZOA#4<oIq)fyOI@")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem broadOK : wideTest 24 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B7
