import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 25 8 10 (memo (fastFinish 25))
def mask : Nat := (eval% MaskColumns.widthMask "c+H;4!)Y*`HN9ol+}&b}J>%8O%b{sK%mv?3j#C9O?eE_`m:(=U:^r6%b=+~`wD`qsfb{EtjlJ(`:~(6duLng;`EH!<:DlRDQx0iCcC}T)hduVtW((o=oK=Lghc:=(h0S@ye^7uvgUT+I^8")
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B10
