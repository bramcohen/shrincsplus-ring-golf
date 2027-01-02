import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B5
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B6.result
def raw := trimStage Profile28B7.data 23 8 5 source
def mask : Nat := (eval% MaskColumns.widthMask "g2K4TJZi|C?rCg`^KKFW?4:26Rlzee{sGezt#8Q_@Y=ELM33hJct@:cx+ufSMUkL%B~=qN@h);#DfWM0yF_q0B<C:~R%AG|JWPrx$fy#?)sETmIw=Bl:HBJtdymDT2:{=q`;`#d$j8OdQ<pO{B;fOy9(!25z*8:w57)k#XszZKMGCH$6!Gj5!WHzuM`FjuGaQ!!{4N*<an5rwd3%Z)tMNCD")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 23
def result := layer 23 raw offers enormous
theorem broadOK : wideTest 23 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 1 := by decide +kernel
theorem part1 : test raw offers 1 1 = true := P f1
private theorem f2 : F mask raw 2 2 := by decide +kernel
theorem part2 : test raw offers 2 2 = true := P f2
private theorem f4 : F mask raw 4 1 := by decide +kernel
theorem part4 : test raw offers 4 1 = true := P f4
private theorem f5 : F mask raw 5 2 := by decide +kernel
theorem part5 : test raw offers 5 2 = true := P f5
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (f0) f1) f2) f4) f5) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B5
