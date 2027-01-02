import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 10 8 9 WidthRun10B10.result
def mask : Nat := (eval% MaskColumns.widthMask "pa3RxqP{cTO3%3zeO5xJenbVr}FmJWC*VJ>{lY`efjmZB^WDIMML46=~2O9`MCE4o3NOFf0vVGa$18+6Kg}6x^{do=kV}*<`_0$}P::Gny~U}+7IFX9$ibWCXsSg8zZ~IK_^!)#l<#cHfA`h{wn&XB_D:|I_r;Us{R&")
def result := mkRes 10 mask raw
theorem ok : Ok 10 mask raw := ok_of 10 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B9
