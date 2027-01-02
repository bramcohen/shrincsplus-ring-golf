import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun16B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun16B5.result
def raw := trimStage Profile17B7.data 16 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "LQ$eA%Fe&hw^mU#=2r~}cy$~l0*ChYDG=L%)cQT%0gX<1s56N:8VS{T9!W0GHL>?F<GTFe#w|{f;TaMx7y4*Amq{8WrhC!3+czEb{X_W*lqE@A~T@otFE{Hb4)>5CDnL$MhT*O__n1#oDO@vu=vy@@3;$dmj#q`p%LKidu;FAqCMZT%E2qvBM^NLTutX{PSv:$(;pSy}JBhD39*co+WBorfuW!0Hwyhi6MEm<JF*i_qHTzWg)h!6P82V*$X%tacs)XxmtJ?F`Psd?s=c$iHcd`v_{f2bWQVskN!OoVvEw_")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 16
def result := layer 16 raw offers enormous
theorem broadOK : wideTest 16 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 2 := by decide +kernel
theorem part3 : test raw offers 3 2 = true := P f3
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun16B4
