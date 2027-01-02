import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B9Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B8
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 7 8 8 WidthRun7B9.result
def mask : Nat := eval% MaskColumns.decMask "++')''$'#';$$P$*$$#8))*#**P''$9S#$#9$$#<V(#=&8'&&$$P%&%%(O%%$$%i''$#$(P%%0%(iO(#(i0(l%U?''$*$$#(O$:P$$##((h**O;$$#(U<(#^?)8#)**Q*9#8**g*#B**U#MA&%:#(#%%0%0O8%0#(#(Q%(#(i00#(j0(|A''$*$$P$8($(R#E$(TMC%0(9P00#(#C((TM|%(#(R(#MMM(("
def result := mkRes 7 mask raw
theorem ok : Ok 7 mask raw := ok_of 7 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B8
