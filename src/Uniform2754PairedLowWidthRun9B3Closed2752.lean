import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B4.result
def raw := trimStage Profile17B7.data 9 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "s)A%pst!qPh)n*esqsEIqYJEl40Jd87I8OG~elTx7^W4dEik;Hz!kmG~JD?Q%y5}`eAB%17P5^-8P`sO@l@%lR2pS@XnyxP#9mQly>fA@hh|rCpyP=&yTRF@Ysh(E%$H|BWQY!Z~+}u!o7G9>_o>QPejHp*mxlZp-;Q|ldZTHlVl0?1`;U^_CqMa)Qy&e(_P(N-R47SNY6>iUec9!g)`4==J`&a>_%DRBWRIEG&UjeA++0L|JglpzEThE)%mO~`n{{`lnqU4Ct&ONJDOVIPkKJdo5V>UNIbo2g=%B(685^2OBA")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(9+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 9 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
