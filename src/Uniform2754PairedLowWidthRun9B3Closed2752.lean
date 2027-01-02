import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
open FastRows
open MaskColumns (F P M)
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun9B4.result
def raw := trimStage Profile17B7.data 9 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "s)A%pst!qPh)n*esqsEIqYJEl40Jd87I8OG~elTx7^W4dEik;Hz!kmG~JD?Q%y5}`eAB%17P5^:8P`sO@l@%lR2pS@XnyxP#9mQly>fA@hh|rCpyP=&yTRF@Ysh(E%$H|BWQY!Z~+}u!o7G9>_o>QPejHp*mxlZp:;Q|ldZTHlVl0?1`;U^_CqMa)Qy&e(_P(N:R47SNY6>iUec9!g)`4==J`&a>_%DRBWRIEG&UjeA++0L|JglpzEThE)%mO~`n{{`lnqU4Ct&ONJDOVIPkKJdo5V>UNIbo2g=%B(685^2OBA")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 9
def result := layer 9 raw offers enormous
theorem broadOK : wideTest 9 raw enormous = true := MaskColumns.wide_of_fits (by decide +kernel)
private theorem f0 : F mask raw 0 4 := by decide +kernel
theorem part0 : test raw offers 0 4 = true := P f0
private theorem f4 : F mask raw 4 5 := by decide +kernel
theorem part4 : test raw offers 4 5 = true := P f4
theorem digits : coherentCheck offers = true :=
  MaskColumns.coherent_of_all (M (f0) f4)
#print axioms digits
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
