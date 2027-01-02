import ShrinkMaskCut2752
import ShrinkMaskColumns2752
import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowDigitCore
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def source := WidthRun25B5.result
def raw := trimStage Profile28B7.data 25 8 4 source
def mask : Nat := (eval% MaskColumns.widthMask "PGG@f<g)GPeGzH}-#rM2ty;|ohNxNo-<BqwCTb@f0GqsvmuGGvxHRlO!Nk63GvP#^X(9D;Y(qJwu{N;42(J*2$C&m`o#!<R)ei#NYpgkW^qJ$2z>!{XG`!H2JJmSC*PVnWX{Gn$>4BIrG?t<*|o<}i%nr$As^)z~~6P*s-lo90dDEJB@r_?wpJ&=emXsOT`x>Q&N0y}5CUPA=}$FcyxhmspSPReuo)$$fqz&ma^Xm27d4K?QzY;tLn9J1uPw$eia!I)bLPuy)n~H&aXQ&L&C0+g8l^#q<F_-Az5Fwn=r*VeAGd*^8Isz<i0ODB&Y97-6LFH0*+N?pfz*Cn8@>a`P-(w2#Un&Yivus2rd01@A;l;X^RRdqo(Q_+}E!Sin|EgKDjxG>vrY82Kz4@4)qAHc^v4vO2o%5OE+0A7abcy+wFkpSabT918$>t<oxpwEoeCHo%#0)?)!B?QCfs@E=38#CNq}Jt$oRJ5Ke<(#ODH<3-++BQHPE_PQmClkChL&y1")
def offers : Columns := MaskColumns.offers mask raw
def enormous := MaskColumns.enormous raw 25
def result := layer 25 raw offers enormous
theorem wideFits : MaskColumns.fits (MaskColumns.wideDigit raw) (3*(25+1)) = true := by decide +kernel
#print axioms wideFits
theorem broadOK : wideTest 25 raw enormous = true :=
  MaskColumns.wide_of_fits wideFits
#print axioms broadOK
theorem fits0 : MaskColumns.fitsSlice mask raw 0 1 = true := by decide +kernel
#print axioms fits0
theorem fits1 : MaskColumns.fitsSlice mask raw 1 1 = true := by decide +kernel
#print axioms fits1
theorem fits2 : MaskColumns.fitsSlice mask raw 2 2 = true := by decide +kernel
#print axioms fits2
theorem fits4 : MaskColumns.fitsSlice mask raw 4 1 = true := by decide +kernel
#print axioms fits4
theorem fits5 : MaskColumns.fitsSlice mask raw 5 1 = true := by decide +kernel
#print axioms fits5
theorem fits6 : MaskColumns.fitsSlice mask raw 6 1 = true := by decide +kernel
#print axioms fits6
theorem fits7 : MaskColumns.fitsSlice mask raw 7 2 = true := by decide +kernel
#print axioms fits7
theorem allFits : MaskColumns.fitsSlice mask raw 0 9 = true :=
  (MaskColumns.appendFits fits0 (MaskColumns.appendFits fits1 (MaskColumns.appendFits fits2 (MaskColumns.appendFits fits4 (MaskColumns.appendFits fits5 (MaskColumns.appendFits fits6 fits7))))))
#print axioms allFits
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
