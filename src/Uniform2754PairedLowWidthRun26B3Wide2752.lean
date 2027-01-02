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
def mask : Nat := eval% MaskColumns.decMask "11##1#1#1V++O+#+#+//O/#/#/+1O1#+#1++O+P+]'O''O'P'33O3#3#3.V.O.#.#.++O+#+#+..O.#.#.`&&O&#&#&V++O+#+#1V'R'#+)/O/#)#/++O+#+#+''O'#'#'e#$#$/4O4#4#4V)/O/#/#/22O2#2#2//O/#/#/))O)#)#))/O/P/))O)P)V.3O3#.#3..O.Q&&O&#&#.&.O.Q8Q.O&&O&#&#&`%P%#%#%+1O1#1#1V''O'#'#+*)O)#)#)++O+#+#1''O'#'#'V$R$P$O$Q..O.#.#.V&&O&#&#&_.%R%#&Q%R%S%Vm3Vm.$'O'#$#'..O.#.g$%O%i8O&#&#.$j$mO$&l.S&O%l&S%O8Q&g%m%jP(0O0#(#$((O(P("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B3
