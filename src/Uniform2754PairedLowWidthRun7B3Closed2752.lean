import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun7B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun7B4.result
def raw := trimStage Profile17B7.data 7 8 3 source
def mask : Nat := eval% MaskColumns.decMask "++##+#+#'S'2$''O'O#$)/O)#)#*''O'#$*(T##'$O$#(O$R9$(O;..O.#&2%&&O&2%*0R#O(''O'#$O&&O%#0(#&%Q(g%P0#9Q(Q(#=''O'#'2$S$*($$O$O#(*)O*#*##'$O$#(O$V(O(i(PD//O/#)2*))O)2**#R#P?))2#**P**g*#R*#M&&O&#%*0O2#%*0(6%%g%#0##S(Q*#0#9OgR00O;(v''O'2$*(Og$*((#$$g$#(g#*O*#9$$g(Q#(g;(UH%%O%#0(6O*#0#6##00g(#9ZMH&&h*m(h((l?g(|I%%*#0(P00("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 7
def result := layer 7 raw offers enormous
theorem broadOK : wideTest 7 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 5 := by decide +kernel
theorem part0 : test raw offers 0 5 = true := P f0
private theorem f5 : F mask raw 5 4 := by decide +kernel
theorem part5 : test raw offers 5 4 = true := P f5
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f5)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B3
