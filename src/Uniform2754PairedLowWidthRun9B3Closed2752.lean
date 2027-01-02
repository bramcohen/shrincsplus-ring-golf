import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun9B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 9 8 3 WidthRun9B4.result
def mask : Nat := (eval% MaskColumns.widthMask "s)A%pst!qPh)n*esqsEIqYJEl40Jd87I8OG~elTx7^W4dEik;Hz!kmG~JD?Q%y5}`eAB%17P5^:8P`sO@l@%lR2pS@XnyxP#9mQly>fA@hh|rCpyP=&yTRF@Ysh(E%$H|BWQY!Z~+}u!o7G9>_o>QPejHp*mxlZp:;Q|ldZTHlVl0?1`;U^_CqMa)Qy&e(_P(N:R47SNY6>iUec9!g)`4==J`&a>_%DRBWRIEG&UjeA++0L|JglpzEThE)%mO~`n{{`lnqU4Ct&ONJDOVIPkKJdo5V>UNIbo2g=%B(685^2OBA")
def result := mkRes 9 mask raw
theorem ok : Ok 9 mask raw := ok_of 9 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B3
