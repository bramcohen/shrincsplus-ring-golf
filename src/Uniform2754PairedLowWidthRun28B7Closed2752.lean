import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun28B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 28 9 7 WidthRun28B8.result
def mask : Nat := (eval% MaskColumns.widthMask "<osNsOfb?$HzXx9d<J62x^7z4GB>xRotIz5B!+nE3k~fn|8JA{?xHF{)>Cwu4XkHNDSWFmm5;v~}0^#$h<`vPVLAr25<<(o@k~MH**WrW8<zpQt;HMT*p24e`m1eqM><yGtXtlckRJ~fT%g7~JbsL_ZHzv_hsYiJX3+}q&9)%^#Xim:q+Dl?!*N(6=UMZZ32hCXS3I$s1PV}sf`KQ8V>z!ODt!x|jWabyzWCU@7{c&)H&PU1<DhceqvSOK7}n%*E$")
def result := mkRes 28 mask raw
theorem ok : Ok 28 mask raw := ok_of 28 mask raw (hf := M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 2)) (K mask raw 8 1))
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B7
