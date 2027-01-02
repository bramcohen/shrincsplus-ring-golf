import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun13B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun13B8.result
def raw := trimStage Profile17B7.data 13 8 7 source
def mask : Nat := (eval% MaskColumns.widthMask "(}e@@MNNP>bo(eC2EiUvFYvod!:4aW{xOLijV&V~xY_MUh+rWZz{D?Mq>nFA&LBSMqE1$Rkkex1&J&Ynw9qra2%w)fO>l>(PPRJtPxN:UDDd|yuLh!<62Qnc^PDUaF=LaV{uK8gj<g`YUxJ;>$MW*C5d5BFL)?:Tz~5Pj8*+my$+o+nW;(0zVHuG")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B7
