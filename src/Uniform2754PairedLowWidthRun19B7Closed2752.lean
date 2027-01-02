import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun19B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 19 8 7 WidthRun19B8.result
def mask : Nat := (eval% MaskColumns.widthMask "z*|kOq~yRI)NCcxhy5Ac{IxfaUPqGH#AL2dePN1R5`HksW?p*9(OSKyu#:@2aOff?eWlM))u0RHUm`y?~)9o$^e_NGG*>TA)VnqF~SOR$*#rMjbiOKq(;anoS|nuNx0K&TPm5fg$H5CPE_a^8|GH%2S&@XbrmmQu~DSn(o^!+iNxP#D%u")
def result := mkRes 19 mask raw
theorem ok : Ok 19 mask raw := ok_of 19 mask raw (hf := M (M (M (K mask raw 0 1) (K mask raw 1 2)) (K mask raw 3 3)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B7
