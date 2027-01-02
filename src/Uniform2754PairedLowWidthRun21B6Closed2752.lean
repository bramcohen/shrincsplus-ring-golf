import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B7.result
def raw := trimStage Profile28B7.data 21 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "14=k9w19H(nAO+#3)9&r<8M8kaZCQ1XB:bS3kOpefoBIGt!xI^^7*QXMXg&0>7E^yq&}e5*$=|p$lwrOU~hV^AYIMtK!Jh|H|$<BpLRFcdTK`@Yh<nsdx_l:oJ?_k_26IX<OQbw{!MdbxTcelF38urj}=vWa4k|TCDn|hNxu;ftq^ER&f58m^dU(Y5fiBGig&JkUHl}@g1mYAT")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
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
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B6
