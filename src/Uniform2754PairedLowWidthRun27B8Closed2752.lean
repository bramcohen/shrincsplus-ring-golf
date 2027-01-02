import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun27B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 27 9 8 WidthRun27B9.result
def mask : Nat := (eval% MaskColumns.widthMask "QX2yVUgm!+qp~|l9qFtoginNd~WhvZ2C#s2&C_e)pCp:6|HYND<L!Nq`S5%bZ%+OxEtJ3AXW~Mp#KqKmHQ{<>EyR|i`fMrShn*5v+0_SVXCoU&!Ddi`v9d5+udx47l5+s1&2yLwmAcVBUS9Y{47i5K:Lc7=MR9dP^^b?A`>2TB1K7i`PvTEW")
def result := mkRes 27 mask raw
theorem ok : Ok 27 mask raw := ok_of 27 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B8
