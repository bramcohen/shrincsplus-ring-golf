import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 11 8 3 WidthRun11B4.result
def mask : Nat := (eval% MaskColumns.widthMask "=bsEahH}5ALKq!?joF7U&^aN?2FSmo<_{_kWG)@KolmAk}?_Vxe:}g&Ma3_eBxwncd3b$FDzpI)rz20}6x0aG>h`^^4|XzCG<NPM0{#waz0;%RZi(hEPjQnJLM`(IWvA}Q&|NlR`?P*5|OOFL^3+*AY;B6M)7P$8T2B8(_<KUN_KrC!DwGXM5jrL")
def result := mkRes 11 mask raw
theorem ok : Ok 11 mask raw := ok_of 11 mask raw (hf := M (K mask raw 0 3) (K mask raw 3 6))
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B3
