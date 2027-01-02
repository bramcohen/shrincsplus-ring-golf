import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B9.result
def raw := trimStage Profile28B9.data 23 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "ubAOUYIoueO5fJ`$U2_>MT5}9<u?pofV{!hZ6#e2B5y4~O|&2g5%Om(hZOFIFm=M!Uiv088i6gUFqY*%s(hadt+mctJs+6arZC!`H|mE$8{spi=Y_3b`tqNY>z~%@K=$|Z&^QC~gJGMIu1umY8J:$V<p:y{=7q<hQ`Z7d``ZBT")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem broadOK : wideTest 23 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
