import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 6 WidthRun14B7.result
def mask : Nat := (eval% MaskColumns.widthMask "Kdp%H<mvQz!hl#:5xodEo^KA_PyxCdC9wFCTAKHNAZ*61$u)++1%7TiREQ(+c;W2H&@@5QOViG+Xvi)yA@P`J2bR|p3`=s*S5O^4@AP#@*MSeD`m#b08?OThQDeCbHDuA&h&=og_>n+BeE^gER6=c6O#YwUk%*{")
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B6
