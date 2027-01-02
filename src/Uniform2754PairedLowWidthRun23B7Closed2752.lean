import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun23B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun23B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 23 8 7 WidthRun23B8.result
def mask : Nat := (eval% MaskColumns.widthMask "pZ+9fdjcYV@+S_C3ttTOFH(N7K2a>RVs@;uglU3$D_MWZ}4sw6`BOuYxPjxMJbyL!(dEXY(Ar8k=517UM1X6%WL)cm?qE;;GNb9An@mPLL`:8M*liq5+oOxN6A&>3O?qV0lt~@uoazE^Iuxe~0(Od#|gO7ArDblzRfh")
def result := mkRes 23 mask raw
theorem ok : Ok 23 mask raw := ok_of 23 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun23B7
