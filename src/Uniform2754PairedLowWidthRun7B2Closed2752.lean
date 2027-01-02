import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B3.result
def raw := trimStage Profile17B7.data 7 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "1{n3r}Vu&)xYiacPu<<Nr+($jIZ_t=Z#n0P2A`y^J2q0rd5g8S7HMns|8)Y^GMMCx~vy*y@Ho35E7TRnqHVb`0REQCxK?Otdw!lFK0LSCCZYB")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem broadOK : wideTest 7 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
