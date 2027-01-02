import ShrinkWidthRows2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun26B7Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B6
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun26B7.result
def raw := trimStage Profile28B7.data 26 9 6 source
def mask : Nat := eval% MaskColumns.decMask "00+.+9P=')O'7.7#.)8+:'+'O')+'8P;T$$'9$8-7+-?&Q&'&9++'*+'8--&-7&7P'&?%&%P%&%7$O%8i++')++'7P'R8)''$'$)7#)*8'@*'$8O$'$T9(($:#7.71.)8P)..P).)#)7*)11##1#8..)>#)*8P*T*#*7##)*P#8--&&--&7Q@%&%P$O&%Q8%&9%&%8O%;T$(%9$((#++')+'8P'R8*'$8))*#*7##';$'7$#$9P>#$((##O(($#8&:%&<O%%&%;&O(P$(P;P(P((%%/%7(Q((%jO##(j--&$-&8Pj%&i(%$:(#$(#7j&h$$%%$#%((##P(T(#(#8$(h:&7%&&%%&Vh(i(7%%h%((l7(7h(#/#8O#((Q/(#;("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B6
