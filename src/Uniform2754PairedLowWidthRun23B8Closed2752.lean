import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 23 8 8 WidthRun23B9.result
def mask : Nat := (eval% MaskColumns.widthMask "ubAOUYIoueO5fJ`$U2_>MT5}9<u?pofV{!hZ6#e2B5y4~O|&2g5%Om(hZOFIFm=M!Uiv088i6gUFqY*%s(hadt+mctJs+6arZC!`H|mE$8{spi=Y_3b`tqNY>z~%@K=$|Z&^QC~gJGMIu1umY8J:$V<p:y{=7q<hQ`Z7d``ZBT")
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B8
