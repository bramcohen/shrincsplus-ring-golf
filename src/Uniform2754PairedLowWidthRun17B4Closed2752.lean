import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowWidthRun17B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun17B5.result
def raw := stage Profile17B7.data 17 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "LQ_y*W|%qT<5nVK8e_73BakgMM6<N@$#>%;b`jrU!_iId~077b+;8^~W55e`Nzo{v+5w1jE4=x^6MV)&ztJW_T}zx2CphXb_ae=Y{&z`5L+c4{O`eUt&m922NTPDM=f~PAYNKLvJF>>F8)f2d^0=iY&KQLI|IQQ?T3GiydsdbACz*B@CI6:+d5E9n7;x|JeczQHn%{Q0*VEE;k3%)Qz6!V)eu;SZ|SRH+fOrG78pX?&PB~^!4J(_e#ND>AGq#)OVfaE%hW1GzbAt?1{9>9_$OU?J_%}IP+(fy_`ZUm!4f4")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 17
def result := layer 17 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(17+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 17 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 2 = true := by decide +kernel
#print axioms fits4
theorem fits6 : MaskColumns.fitsSlice mask raw 6 3 = true := by decide +kernel
#print axioms fits6
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 fits6))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
