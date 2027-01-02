import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B4.result
def raw := trimStage Profile28B7.data 19 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "T)(HY>b+^EZot$+S@u`$)8TP)1$<J;Q+P4fEQc6=Mf+=ZU8S|}eTe|OVJVAjgh5*t(Q`{nQdhDuWeJ%!+EFmB>ZwjN#e&Jg^Eja+9Eu(bFQ3UI9Gbi>1+^cf}I9x$}WF|N#WT**ID3otU`t4Cmi$sg#U8Z}*n@MvTNYfK#mO75BF(teRTx9a>n(yNg<")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem broadOK : wideTest 19 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 3 := by decide +kernel
theorem part5 : test raw offers 5 3 = true := P f5
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f2) f5) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B3
