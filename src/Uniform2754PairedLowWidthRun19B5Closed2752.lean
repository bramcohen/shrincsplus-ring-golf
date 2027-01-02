import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 5 WidthRun19B6.result
def mask : Nat := (eval% MaskColumns.widthMask "14y4u%KC^htc>l:goMW_u9S>@Z%97gZLTvK$n{$dRnQ_eNGDx86iRK=g#hXc`|RQb66+d9Li=)?1^Tl9ONvhfP8zOz<RGJ*lGXdOPIP|~ht+MBV^UlN6lGYUX~4y>Wm%$77~j%`+3lpy3c?1hFzx$)C?)~0_(#d|i(`QztV@&Hs>b%f+HGmpE+PH+8ffivC_EZR)>H1(sz*Xh0")
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B5
