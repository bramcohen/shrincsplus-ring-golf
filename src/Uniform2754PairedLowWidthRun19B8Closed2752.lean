import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun19B9.result
def raw := trimStage Profile28B9.data 19 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "IJ0eqt<edS7x9Jp_OIs?yWYCMY&ElbPP;onC3aPE~s5Bu_J;ooAfDR~{Ey{q?^KymtCTYOct@qp~zXmi;3OqXhR5~mjqPgWFRH{$ha>O>_R)a6f9Ycc{^bU}L%:80^a$CCJ=bQ@e8w(UU*0+vQ=0^L3>")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 19
def result := layer 19 raw offers enormous
theorem broadOK : wideTest 19 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 3 := by decide +kernel
theorem part2 : test raw offers 2 3 = true := P f2
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B8
