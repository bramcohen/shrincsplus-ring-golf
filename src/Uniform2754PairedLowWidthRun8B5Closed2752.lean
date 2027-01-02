import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 5 WidthRun8B6.result
def mask : Nat := (eval% MaskColumns.widthMask "mVu{HR{(fN3R6$k;qJ93u!si(nV<9}K<EsQL3=9`a8zkoCFTWtIP{;g7z#xPqQu>4_`j1:>f9K=1U>g?nbP3upPftMzTu:E3ip+uqoIV5Krp9:?{DY*f)JlBt3|UbZJE1bpb_@?9Wtna=?o2~SXXEnq~_q+4j2)MEt5s~&@ZrVZPlm_%wOnMPB*hVWK6nWH?kwcLDSj!YSHl<0&!nd)|I7W&nB%{@7")
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 2) (K mask raw 2 7))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B5
