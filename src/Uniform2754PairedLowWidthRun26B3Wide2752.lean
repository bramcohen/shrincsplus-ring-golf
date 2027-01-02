import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B4.result
def raw := trimStage Profile28B7.data 26 9 3 source
def mask : Nat := eval% MaskColumns.decMask "00##0#0#0V++O+#+#+..O.#.#.+0O0#+#0++O+P+]'O''O'P'22O2#2#2-V-O-#-#-++O+#+#+--O-#-#-`&&O&#&#&V++O+#+#0V'R'#+).O.#)#.++O+#+#+''O'#'#'f$#$.3O3#3#3V).O.#.#.11O1#1#1..O.#.#.))O)#)#)).O.P.))O)P)V-2O2#-#2--O-Q&&O&#&#-&-O-Q7Q-O&&O&#&#&`%P%#%#%+0O0#0#0V''O'#'#+*)O)#)#)++O+#+#0''O'#'#'V$R$P$O$Q--O-#-#-V&&O&#&#&_-%R%#&Q%R%S%Vn2Vn-$'O'#$#'--O-#-h$%O%j7O&#&#-$k$nO$&m-S&O%m&S%O7Q&h%n%kP(/O/#(#$((O(P("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B3
