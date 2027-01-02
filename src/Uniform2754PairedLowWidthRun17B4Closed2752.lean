import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B5Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 4 WidthRun17B5.result
def mask : Nat := (eval% MaskColumns.widthMask "LQ_y*W|%qT<5nVK8e_73BakgMM6<N@$#>%;b`jrU!_iId~077b+;8^~W55e`Nzo{v+5w1jE4=x^6MV)&ztJW_T}zx2CphXb_ae=Y{&z`5L+c4{O`eUt&m922NTPDM=f~PAYNKLvJF>>F8)f2d^0=iY&KQLI|IQQ?T3GiydsdbACz*B@CI6:+d5E9n7;x|JeczQHn%{Q0*VEE;k3%)Qz6!V)eu;SZ|SRH+fOrG78pX?&PB~^!4J(_e#ND>AGq#)OVfaE%hW1GzbAt?1{9>9_$OU?J_%}IP+(fy_`ZUm!4f4")
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B4
