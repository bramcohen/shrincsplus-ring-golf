import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B9
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B10Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B10.result
def raw := trimStage Profile28B9.data 25 8 9 source
def mask : Nat := (eval% MaskColumns.widthMask "2eFu|I~5H~cr>*Ua1:0<zpV4u)dKfRV7cRM*ryk|Jy&J7CX!F!Li_SgWM#a0&PC?UFel7VUNI}0IHU%2LS&Qe<u1X|sQa$WL#COOlifjFQ+A!RMLgw&(P:5f%CKt=i<2?1+DsX!a}SqY(7cSyi@PoKYxq(8`U&Pn}#`+ukcce8L5n_DyCEzQUvyb|v%UODa8alDWN<})wms")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem broadOK : wideTest 25 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 1 := by decide +kernel
theorem part0 : test raw offers 0 1 = true := P f0
private theorem f1 : F mask raw 1 3 := by decide +kernel
theorem part1 : test raw offers 1 3 = true := P f1
private theorem f4 : F mask raw 4 3 := by decide +kernel
theorem part4 : test raw offers 4 3 = true := P f4
private theorem f7 : F mask raw 7 2 := by decide +kernel
theorem part7 : test raw offers 7 2 = true := P f7
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (M (M (f0) f1) f4) f7)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B9
