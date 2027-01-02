import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun8B4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun8B3
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun8B4.result
def raw := trimStage Profile17B7.data 8 8 3 source
def mask : Nat := (eval% MaskColumns.widthMask "5r3gf~&eu=%dG7^5sGzExs|DFahDfEVKmR$W;cZ`uuTJOdzVCPQE049(p)}O52!!XVm#W>bEa{uqC$A})5em$n&{qOB>7U_@GT2HOMuo{RXpCU2qJQC{ngU%{pd!(=Kwv4<{H74Oe^!_vwB!VuEXb;)Wl)OUcfE$Z(Y5TzPbK^8VI8i199J:l!jiO|r8wDYQ~S3_ZEXf?Y>dH~sCn9<bCDbYwuuHp;zlNp@ncSf+cn(PrxB<eATM^R2JJ={2O6&l{tQn&yQ5fH@p|_?nhiNMG@+<Fc<PmFsern~!aVC6IU253FTl{@FE:ip~W>%mQ_z#!wplN*4iNgM*")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 8
def result := layer 8 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(8+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 8 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 4 = true := by decide +kernel
#print axioms fits0
theorem fits4 : MaskColumns.fitsSlice mask raw 4 5 = true := by decide +kernel
#print axioms fits4
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 fits4)
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun8B3
