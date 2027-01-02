import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 6 WidthRun23B7.result
def mask : Nat := (eval% MaskColumns.widthMask "3n`+=ncbCgw1IWIX^cuWGu`~!uA(Mqf?=iDn>9BB1E~K@>7:rm+QnDB<&SMOio5qrUd;BhwluOfxhp:5!Ke&2wcwp86Sz&4JLhURN(6wLTTR8YE>lQ;5Jd2%k)3(T3:}$mElo@vV?chzy0mBEY=F~bVnI#*_>uiCYW113Dl_%o}!S)wMy0Gp*VQIdNOyne)TS9|FeQ5>TeoBpQycSz2zX73);?hF4eLV2Z5jHv%")
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B6
