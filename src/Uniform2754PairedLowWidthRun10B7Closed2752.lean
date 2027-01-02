import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 10 8 7 WidthRun10B8.result
def mask : Nat := (eval% MaskColumns.widthMask "Fe})|GzU2pJ?3#BX=i_(}>k?cY9iP@Da&cRgN?s?F9yhP^uYbtQ^F9Jrq8>vg}V:CjFAOeZ{lX+S6?c6<vZ170NbM3KD?0$n:#gX>uU$1qA|o~cKv7fu<_rW7AjS5c=fB3M{uF>4eN")
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B7
