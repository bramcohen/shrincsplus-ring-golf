import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun14B8Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B7
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 14 8 7 WidthRun14B8.result
def mask : Nat := (eval% MaskColumns.widthMask "J{qNx@Qy{>ojGz=J`I)|2c`O:3C^mz!C9<8;7L`Wr40}>f=3dxbc2o%X9Vjvz6%P|&Y4nR;a=MMm}{EGn#I8HG`t+IOLSKci(9T$9P;IX?BT|M:1Nb}Pd0k:^<q<A3no@{?Lps1ze1ReSct6CJ7aP:41z`U2:ta")
def result := mkRes 14 mask raw
theorem ok : Ok 14 mask raw := ok_of 14 mask raw (hf := M (M (K mask raw 0 2) (K mask raw 2 4)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B7
