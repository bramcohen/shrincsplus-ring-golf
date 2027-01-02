import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B5.result
def raw := trimStage Profile28B7.data 26 9 4 source
def mask : Nat := eval% MaskColumns.decMask "00+.0+8P+R+O.+7''33.1.).))00+9''P)+'P++''O7$T$R8$*22-+-8&P:&--&'-&8+7)+'8-:&7O&'-&S9%%Q-OhQ&%%O+7.++'7P8R')'7$$..)#.*)**++''+'7$P*'$'$Q7$7(P$P((''$Q##33.1.).))P9O..)#.))*)441#1#8..)).)8P#)*)**P7S**O*##))P#P22-8&7V--&:%P$-O%Q&P&Q%&7%O&8%7$--&%P$$&&%O$%(#00+)0'8P'R++'*+O$$).*#)**##00''+''$$++'#'$$(Q$Q(''$(P##P7(P--&&-&7%T%%&-%%&%7$--&$P$Q8%7O%$&%%((&&%8/(#P(&(%hO((%((i2-'i%&h-kP&$-$%$$'+$#'($##j-%%$$O$#&($##O%$&$Ph$#%#(k#$#8--&&mT7%$&h((P#&n&h((&&%i(hO$hS(n#h"
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B4
