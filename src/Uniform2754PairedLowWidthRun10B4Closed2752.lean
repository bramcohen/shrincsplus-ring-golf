import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun10B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun10B5.result
def raw := trimStage Profile17B7.data 10 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "WCpwPdr9e65Q&FS{kO2^Ls$VSLU^K&B4bY6O93+0$RlIX4BpnmN+>4S}zu^Q#Ulb#~+k3UVq`tUZP8&)*7C)!k_D(esk)4Jn?MqK;B^C%vyLe9OCha>mV6WYF3cmiGS_8iPQEO!0!w9V1<In&iGgAn^E9OYt^n7$CB#?h>$49BVtrgUc5)BIRn^i7$d!r0(=qnV?+Nqdh{?}|26hcR#JrV5915Bmxb3UEDQ}{dW)Rcxehl}i<V9{wKYPRxQ^lv^Pu}>x")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem broadOK : wideTest 10 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B4
