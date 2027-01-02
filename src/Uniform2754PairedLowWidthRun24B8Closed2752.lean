import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun24B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 24 8 8 WidthRun24B9.result
def mask : Nat := (eval% MaskColumns.widthMask "2h4G}g&hhm_hwoAix@Y5#FFYz(3fyeWSE~jI)37;!8{jTmEMsBZJ#@6#v)bC{Wr@Y^8hGDC%_Nf|YjR3wxXpdh7+s%%Oqp~+{NOxN4aNNP}k:Mh|6IjZ+dW133z{P:@+CM|%>vNjZ")
def result := mkRes 24 mask raw
theorem ok : Ok 24 mask raw := ok_of 24 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun24B8
