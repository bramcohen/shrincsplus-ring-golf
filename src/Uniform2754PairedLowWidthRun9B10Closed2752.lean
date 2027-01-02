import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 9)
def raw := trimStage Profile17B9.data 9 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "4=TJ0^BU#~Hf$|03zJ&D0GAKp4`#H`vn&g(my{955IkwhIkr?j!+Mz~K!936$9BnPaEaXXcXRyy2CM>}r3^xf$@>#5ohn#C_WS~D;39}`<`d*69Q=+M3#9@2")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem broadOK : wideTest 9 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B10
