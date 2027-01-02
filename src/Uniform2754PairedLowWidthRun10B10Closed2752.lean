import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun10B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 10)
def raw := trimStage Profile17B9.data 10 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "1OkYxg<J%zkSRU104)8}`(A}$xX^:B}VIL=G#ge66KsvE7DWzFO^6mDq2JddFFuM8k)5PvO+d`^1mN!l5T+4i=O71i3O:L`KNUap*dNFTB%onvIv=nz5BLy9KE?qH?w|Mf7WxkmwB^;gdH~DbJ:=wYHiwc")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 10
def result := layer 10 raw offers enormous
theorem broadOK : wideTest 10 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun10B10
