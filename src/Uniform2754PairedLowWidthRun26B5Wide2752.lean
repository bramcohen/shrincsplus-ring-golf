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
def mask : Nat := eval% MaskColumns.decMask "00+.0+8P>.O'+'.71.7))+@)O'7O'++'S'V9$-2-+-D&'O&7+7)+'8-:&7O&'-&S;V;%%$+7.++'7P8P'+')'9).)#)7**++';P*P$$':$R$'$R$:(.71..)7P9Q)#)917#1#8..)).);#)7**P8*R*)*R*Q##-:&7O&S?-&$R-O>%P%%O%&7%Q&%&%R%R$+7)+'8O''R8*'7$$))*#)*8++'=$*'$8P$V8((S((#--&<R%P&%%&%8P$Q$P&7O%P%&%7$%:/%(&&%(O%h%7O(l'-jP&Ri$i$7'$#$$(##&-&%&%l#%$$((%O$O(P%(#%((##P($#8&C%%k%%(7%O#%(8&Ok$%%/h((##O((O#R#/#8//##("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B5
