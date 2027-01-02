import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 4 WidthRun9B5.result
def mask : Nat := (eval% MaskColumns.widthMask "1X*`sfa5DT:`Js9v8NVI;{G**mXhve0%!}IUS2iyAO05}Rgfu((eBx=`Dje6&gA1*u1:$g$WzzhoTrVt5p|gRuoR0d>HXbo4NE@g:uZ{N1B3d)1}ab?U<r6v9zXAvj7+_&e)tK}ZF=PfVtqo*6#dp!fCiz*JULaVb<~%:m;sQCc{`bh6IrLdZb6TwGtHqB%M%7:gv)gNO>5kK*(3)ERqfS4gaV4MpkW^*e1")
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B4
