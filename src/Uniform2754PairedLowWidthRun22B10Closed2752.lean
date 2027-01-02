import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 22)
def raw := trimStage Profile28B9.data 22 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "31r;eM9j(2^pDP>+2+X(oS{ZdCC~<2uVBXztbc&FXd4SG;KyEay@Frp6JQ`}TLl9|jqpAMj6Jfs&?xkE:r0f~F?xbhihL6HkG~$$&l6cm4t@Ar<`QC~w!fG9rqjqUnN~tS!O2L2n*2*_X^;sRpA&zJU")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 22
def result := layer 22 raw offers enormous
theorem broadOK : wideTest 22 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 3 := by decide +kernel
theorem part0 : test raw offers 0 3 = true := P f0
private theorem f3 : F mask raw 3 6 := by decide +kernel
theorem part3 : test raw offers 3 6 = true := P f3
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f3)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B10
