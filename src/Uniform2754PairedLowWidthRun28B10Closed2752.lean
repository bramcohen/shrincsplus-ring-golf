import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 28)
def raw := trimStage Profile28B9.data 28 9 10 source
def mask : Nat := (eval% MaskColumns.widthMask "1N6JE!W=*F^hH{r#N_n%m%WOz$LFAnhs?)XB#_*1Xn#0Eixs9!y{p:0{Pz$Y08gXohZNQi15I%244Iab<Uf)sWmSlcU>BQ?H?PH+jTTZ0J<rwKJ}fynN*s4C#o5wi4E6$(K8#*rhZ5;;CHe;P&>+5jTBayH6pK$XCG!9pG>%Gh4*3n#F;d2&kPnFW@BH#0eJU:;NJhDeO;W20<G:kLmZxXH5@lhi")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 28
def result := layer 28 raw offers enormous
theorem broadOK : wideTest 28 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 2 := by decide +kernel
theorem part0 : test raw offers 0 2 = true := P f0
private theorem f2 : F mask raw 2 4 := by decide +kernel
theorem part2 : test raw offers 2 4 = true := P f2
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (f0) f2) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B10
