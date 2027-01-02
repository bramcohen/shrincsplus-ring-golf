import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun18B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun18B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun18B9.result
def raw := trimStage Profile28B9.data 18 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "d)L8CfI`zmpD>{`zli|%>nF`%Dh%(ao1uxNk$dU8fuwW=2Q{XcTI=4JKX$Y~LA1hU:GJ!W6n:^$OzZtU:O|~h^M3Z0q2>MG+6PhfD^bOXxaR2z;ED)T80&<d?~6H6IjYI=<CcZt2i|gKDb")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 18
def result := layer 18 raw offers enormous
theorem broadOK : wideTest 18 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun18B8
