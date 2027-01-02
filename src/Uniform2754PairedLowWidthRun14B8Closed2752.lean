import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 14 8 8 WidthRun14B9.result
def mask : Nat := (eval% MaskColumns.widthMask "32BVHtkd0qL=gem>MuvWsv:PmgrxZ2PBH(w)wTo2Ng{FH=#xrHCQ%KPJ&5ek<X#$sp;x>jid)yleApVJyT`HdsBo|rI8*:GJCw9TfMm&<U7*K<7:>?+F>vZ&+})#kg1w*`Sfxckyo6#+_th$i$dd)x)")
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B8
