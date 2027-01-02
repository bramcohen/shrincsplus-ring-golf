import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B8.result
def raw := trimStage Profile17B7.data 7 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "TxE*9)UGWc:0x7@>c6^LkF0wVeYI<~AP1i_9UjT)QXC=#0NAYgB>|38sMrZ8Y7IL=s$o4M7*9dU}vh1+VP|065{!oHcIn?xxZws~dy!yT9`4?|uOKMRK)Zhx!mnpVJ%~J$a;jatDPXze(0mgs5KhOo{|1<LGD:aymNlt~~eXe>w}W<>i@>YTCC#zj!%")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem broadOK : wideTest 7 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B7
