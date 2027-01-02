import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun15B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun15B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun15B3.result
def raw := trimStage Profile17B7.data 15 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "UT>FU4)%H$vN$^e<@V*>Ey&DmM~54YE65Kc=ye(C6zAH+vAunHZ{LZME9N0_*a$5@W7pF{R2lBme5#=E#VF|30Z<k4lhS=sIr_R6}DB2t<D:16i=_0")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 15
def result := layer 15 raw offers enormous
theorem broadOK : wideTest 15 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun15B2
