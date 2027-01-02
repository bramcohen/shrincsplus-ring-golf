import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B9.data 28 9 9 WidthRun28B10.result
def mask : Nat := (eval% MaskColumns.widthMask "7t<GS_oe%Zw|{Ur85H+Q(JkJS3?8R7;T=7wEndCw=JL4}nT~#~C!WD#L0plrj3zgQs8q85F*UMX@HXy6%@1sdUC9UJome}C|zF912?@ru6m1F!%)evB#$jO@>q0#K7!zVJ{~2#CI&|`W0maRD:D2syZ}8ZQ4U`%V4)Wvn7N&>aKb!57kExz62)UwnVXoC#qh3HcAYVnb2R|e6V>qCt8~r9w@zX);?")
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B9
