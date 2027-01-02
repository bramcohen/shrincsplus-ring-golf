import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun13B10
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := memo (fastFinish 13)
def raw := trimStage Profile17B9.data 13 8 10 source
def mask : Nat := (eval% MaskColumns.widthMask "1E*(3O;t#:myR5(EdGGr<O5?;NLvZuCb1$}e=9cW97KIq?xm+XiijBQ0{7Q+a=;Tl9XqCC57BF0Wf2z<lf{O}jP2IYrzUcJos<X%KwTW<Yvz7#!~ggCSP04q**%k~~2)}K}Kn*S9gb1{yDs!il8")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 13
def result := layer 13 raw offers enormous
theorem broadOK : wideTest 13 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 9 := by decide +kernel
theorem part0 : test raw offers 0 9 = true := P f0
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (f0)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun13B10
