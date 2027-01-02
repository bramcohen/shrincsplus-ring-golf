import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun23B7.result
def raw := trimStage Profile28B7.data 23 8 6 source
def mask : Nat := (eval% MaskColumns.widthMask "3n`+=ncbCgw1IWIX^cuWGu`~!uA(Mqf?=iDn>9BB1E~K@>7:rm+QnDB<&SMOio5qrUd;BhwluOfxhp:5!Ke&2wcwp86Sz&4JLhURN(6wLTTR8YE>lQ;5Jd2%k)3(T3:}$mElo@vV?chzy0mBEY=F~bVnI#*_>uiCYW113Dl_%o}!S)wMy0Gp*VQIdNOyne)TS9|FeQ5>TeoBpQycSz2zX73);?hF4eLV2Z5jHv%")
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
private theorem f4 : F mask raw 4 2 := by decide +kernel
theorem part4 : test raw offers 4 2 = true := P f4
private theorem f6 : F mask raw 6 2 := by decide +kernel
theorem part6 : test raw offers 6 2 = true := P f6
private theorem f8 : F mask raw 8 1 := by decide +kernel
theorem part8 : test raw offers 8 1 = true := P f8
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (M (M (f0) f1) f2) f4) f6) f8)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
