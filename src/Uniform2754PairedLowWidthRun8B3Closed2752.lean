import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile17B7.data 8 8 3 WidthRun8B4.result
def mask : Nat := (eval% MaskColumns.widthMask "5r3gf~&eu=%dG7^5sGzExs|DFahDfEVKmR$W;cZ`uuTJOdzVCPQE049(p)}O52!!XVm#W>bEa{uqC$A})5em$n&{qOB>7U_@GT2HOMuo{RXpCU2qJQC{ngU%{pd!(=Kwv4<{H74Oe^!_vwB!VuEXb;)Wl)OUcfE$Z(Y5TzPbK^8VI8i199J:l!jiO|r8wDYQ~S3_ZEXf?Y>dH~sCn9<bCDbYwuuHp;zlNp@ncSf+cn(PrxB<eATM^R2JJ={2O6&l{tQn&yQ5fH@p|_?nhiNMG@+<Fc<PmFsern~!aVC6IU253FTl{@FE:ip~W>%mQ_z#!wplN*4iNgM*")
def result := mkRes 8 mask raw
theorem ok : Ok 8 mask raw := ok_of 8 mask raw (hf := M (K mask raw 0 4) (K mask raw 4 5))
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B3
