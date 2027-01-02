import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun24B9.result
def raw := trimStage Profile28B9.data 24 8 8 source
def mask : Nat := (eval% MaskColumns.widthMask "2h4G}g&hhm_hwoAix@Y5#FFYz(3fyeWSE~jI)37;!8{jTmEMsBZJ#@6#v)bC{Wr@Y^8hGDC%_Nf|YjR3wxXpdh7+s%%Oqp~+{NOxN4aNNP}k:Mh|6IjZ+dW133z{P:@+CM|%>vNjZ")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 24
def result := layer 24 raw offers enormous
theorem broadOK : wideTest 24 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 2 := by decide +kernel
theorem part1 : test raw offers 1 2 = true := P f1
private theorem f3 : F mask raw 3 3 := by decide +kernel
theorem part3 : test raw offers 3 3 = true := P f3
private theorem f6 : F mask raw 6 3 := by decide +kernel
theorem part6 : test raw offers 6 3 = true := P f6
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f3) f6)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
