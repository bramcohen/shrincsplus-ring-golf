import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun12B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 12)
def raw := trimStage Profile17B9.data 12 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "1F0iAY(EuWujwhtV_Q)h3(mdDZn)KN)CAvE05Qh&:L~QsSV=f)K?Gnu{``8AQXkH2>>18QNw_$%?v>Tz5mg7@huAgyT:nvP5%*=;4g6*9}=q$6SG%SOAm2{RpUOM;nhvAd;^3+rKpf3P`0NwhLR")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 12
def result := layer 12 raw offers enormous
theorem broadOK : wideTest 12 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun12B10
