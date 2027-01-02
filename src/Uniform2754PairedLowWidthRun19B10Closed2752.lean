import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 19 8 10 (memo (fastFinish 19))
def mask : Nat := (eval% MaskColumns.widthMask "32BVHgbu>s{POv=tX9bxo##9i=}#kYy|oM8=(OxuopWyWHSw_v5288eaKQwH)8OI>(Ko5?6}dk@`YJQ@&Up||)zA$4L{gr3@HdlH3<cS@B:PM9IWY)#*fGpguloxaNMk3i3BKs6A~T70HN{j|lhue?`")
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B10
