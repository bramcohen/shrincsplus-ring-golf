import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun21B3Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B2
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun21B3.result
def raw := trimStage Profile28B7.data 21 8 2 source
def mask : Nat := (eval% MaskColumns.widthMask "R1F%ghlmefDaW4Y3z@Ga_;S<0xo)ve;M9fFOk5tActhTCL_xGpLsqi3^ns*BY;EH25^*>g{X_4JeUy`Y2@_cJEK<iw3;;d1Et:jYrQQ=<G&~jQPigY")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 21
def result := layer 21 raw offers enormous
theorem broadOK : wideTest 21 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B2
