import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B10.result
def raw := trimStage Profile17B9.data 8 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "Gmd&:kL*Rb&qXYpKMd|gXNKnf4^pPjk0GAho1@kNkTza6M@>`eSOX)m0C$gw+G1&$O((HEbKCz4nAcFzi|ge&02z+SiYv&(Ylbwtx>zoZot*+$z<L?<7(AM(kAJQ?V2SFZQP~O)0r`G*g*TV0")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem broadOK : wideTest 8 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B9
