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
def mask : Nat := eval% MaskColumns.decMask "11+/+:P>')O'8/8#/)9+;'+'O')+'9P<T$$':$9.8+.@&Q&'&:++'*+'9..&.8&8P'&@%&%P%&%8$O%9h++')++'8P'R9)''$'$)8#)*9'A*'$9O$'$T:(($;#8/82/)9P)//P)/)#)8*)22##2#9//)?#)*9P*T*#*8##)*P#9..&&..&8QA%&%P$O&%Q9%&:%&%9O%<T$(%:$((#++')+'9P'R9*'$9))*#*8##'<$'8$#$:P?#$((##O(($#9&;%&=O%%&%<&O(P$(P<P(P((%%0%8(Q((%iO##(i..&$.&9Pi%&h(%$;(#$(#8i&g$$%%$#%((##P(T(#(#9$(g;&8%&&%%&Vg(h(8%%g%((k8(8g(#0#9O#((Q0(#<("
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 26
def result := layer 26 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(26+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 26 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B6
