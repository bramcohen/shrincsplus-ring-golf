import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 13 8 2 WidthRun13B3.result
def mask : Nat := (eval% MaskColumns.widthMask "UT>FU4=&8w!G$<sqZ9NuI?krKU}oJ$vabH|G*C}Jmt~c}R+za<~KD<*EY5OcMU+nQ{!h)(PT%Y>^&H4Ed#EjhwysJ<=*Rj`oEv_kBJp:Mf>nXa*pCX")
def result := mkRes 13 mask raw
theorem ok : Ok 13 mask raw := ok_of 13 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B2
