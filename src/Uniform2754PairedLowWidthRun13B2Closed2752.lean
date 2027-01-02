import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B3.result
def raw := trimStage Profile17B7.data 13 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "UT>FU4=&8w!G$<sqZ9NuI?krKU}oJ$vabH|G*C}Jmt~c}R+za<~KD<*EY5OcMU+nQ{!h)(PT%Y>^&H4Ed#EjhwysJ<=*Rj`oEv_kBJp:Mf>nXa*pCX")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B2
