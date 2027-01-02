import Uniform2754PairedLowProfile17B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B9.data 8 8 9 WidthRun8B10.result
def mask : Nat := eval% MaskColumns.decMask "+'')''$$#';R$*$$#8))*#**P'$:Q'$#$#9$$#<V(#=&&%'%&hP&%%(O%%($%i'$$#$(P%%0%(iO(#(i0(l%U?''$*$$#(#$;R##(#9**O;$$#(UE(U?))*#**S9P**g*i?**TMC%;#(P0%0O8%0#(#:%%(#(Q00#(j0(|A''$#$$P$8($(R#E$(TMC%0#(8P0P#C(UM|%(#(R(#MMM(("
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B9
