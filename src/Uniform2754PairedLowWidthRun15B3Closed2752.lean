import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B4.result
def raw := trimStage Profile17B7.data 15 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "T0;|wlRWS{nRhFp`P?V~a$Bs*bAf0O_e2S#i|?O&HTNdv`aCzB:espqlY(2hUZ{dYA^Kxnqj0c:#K38P?YbqjR:QE~3^`J)*Aybf!=DL|pcX`Ri=<*?fy@nae4>Nje*lRBpii{~*4|8PRlRMDqr9*%pNo*6wOI(gZBT@0Wiurc~%ilAYIhb1M0#iOJ9")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B3
