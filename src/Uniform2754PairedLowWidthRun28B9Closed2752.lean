import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun28B10.result
def raw := trimStage Profile28B9.data 28 9 9 source
def mask : Nat := (eval% MaskColumns.widthMask "7t<GS_oe%Zw|{Ur85H+Q(JkJS3?8R7;T=7wEndCw=JL4}nT~#~C!WD#L0plrj3zgQs8q85F*UMX@HXy6%@1sdUC9UJome}C|zF912?@ru6m1F!%)evB#$jO@>q0#K7!zVJ{~2#CI&|`W0maRD:D2syZ}8ZQ4U`%V4)Wvn7N&>aKb!57kExz62)UwnVXoC#qh3HcAYVnb2R|e6V>qCt8~r9w@zX);?")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem broadOK : wideTest 28 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
