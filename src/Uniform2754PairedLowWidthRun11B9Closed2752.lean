import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 11 8 9 WidthRun11B10.result
def mask : Nat := (eval% MaskColumns.widthMask "TV52gvqa*?u1M$_vNxC<7ifE4>_(jEH;>vitV3M&$}DRto6P<nY8k&A!|wnZ7AU$q@KsU)RUCqJnA%f~|vb+jt>&RePIKB|e##A$_q)4n:IadEXsk37O)|<)Y")
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B9
