import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowWidthRun17B6Closed2752
import Uniform2754PairedLowTrim
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun17B5
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := stage Profile17B7.data 17 8 5 WidthRun17B6.result
def mask : Nat := (eval% MaskColumns.widthMask "6~FCc6>eJOW7^Rl+|4bfu`OzlF8YUHqg)I)P*dsl{iH;>):^rOFPR}=JD<S9Pu%C_ks=~a9(RO121u(c><)@udRbr33=)k#gD2^)$^}cJt7G;!glCNZ(GlIF#7ZHO#Fmn3QoHMpE`_a<wMOX=@{Pk84RkMJdJ~qlhG~5bn)FieLytFK%3VkJb=X&Bkg?N<gRoAvsgmvy_jj8nW*}J0EIWw")
def result := mkRes 17 mask raw
theorem ok : Ok 17 mask raw := ok_of 17 mask raw (hf := M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 2)) (K mask raw 6 3))
end Alias29.PairLite.Tape.P1.Compact.WidthRun17B5
