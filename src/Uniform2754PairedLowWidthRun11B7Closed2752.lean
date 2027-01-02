import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B8.result
def raw := trimStage Profile17B7.data 11 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "r+4;F!y12!L~3+~~qfiGvGBerBRznwRc`^U2jO#yUJr!u6Vvi9~j2F&i{vp<cv*lGRktr|LGp+L8|4ZJfQ<}z%N=rN^0XFNKQnJGo1tW3W_GTpBnk>n~pPFYxo?0h=P&TXfaPSpGk(f{4tDKMH|m08ZapAZcgPt}Pnp")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem broadOK : wideTest 11 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B7
