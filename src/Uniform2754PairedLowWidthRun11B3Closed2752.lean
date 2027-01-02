import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun11B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun11B4.result
def raw := trimStage Profile17B7.data 11 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "=bsEahH}5ALKq!?joF7U&^aN?2FSmo<_{_kWG)@KolmAk}?_Vxe:}g&Ma3_eBxwncd3b$FDzpI)rz20}6x0aG>h`^^4|XzCG<NPM0{#waz0;%RZi(hEPjQnJLM`(IWvA}Q&|NlR`?P*5|OOFL^3+*AY;B6M)7P$8T2B8(_<KUN_KrC!DwGXM5jrL")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 11
def result := layer 11 raw offers enormous
theorem broadOK : wideTest 11 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B3
