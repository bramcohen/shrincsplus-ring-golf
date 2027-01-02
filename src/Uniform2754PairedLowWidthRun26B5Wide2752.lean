import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B6Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B6.result
def raw := trimStage Profile28B7.data 26 9 5 source
def mask : Nat := eval% MaskColumns.decMask "11+/1+9P?/O'+'/82/8))+A)O'8O'++'S'V:$.3.+.E&'O&8+8)+'9.;&8O&'.&S<V<%%$+8/++'8P9P'+')':)/)#)8**++'<P*P$$';$R$'$R$;(/82//)8P:Q)#):28#2#9//))/)<#)8**P9*R*)*R*Q##.;&8O&S@.&$R.O?%P%%O%&8%Q&%&%R%R$+8)+'9O''R9*'8$$))*#)*9++'>$*'$9P$V9((S((#..&=R%P&%%&%9P$Q$P&8O%P%&%8$%;0%(&&%(O%g%8O(k'.iP&Rh$h$8'$#$$(##&.&%&%k#%$$((%O$O(P%(#%((##P($#9&D%%j%%(8%O#%(9&Oj$%%0g((##O((O#R#0#900##("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B5
