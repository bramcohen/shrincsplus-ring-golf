import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun14B9.result
def raw := trimStage Profile17B9.data 14 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "32BVHtkd0qL=gem>MuvWsv:PmgrxZ2PBH(w)wTo2Ng{FH=#xrHCQ%KPJ&5ek<X#$sp;x>jid)yleApVJyT`HdsBo|rI8*:GJCw9TfMm&<U7*K<7:>?+F>vZ&+})#kg1w*`Sfxckyo6#+_th$i$dd)x)")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 14
def result := layer 14 raw offers enormous
theorem broadOK : wideTest 14 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 7 := by decide +kernel
theorem part2 : test raw offers 2 7 = true := P f2
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f2)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B8
