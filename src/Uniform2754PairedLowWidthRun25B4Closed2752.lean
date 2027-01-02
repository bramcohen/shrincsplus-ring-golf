import Uniform2754PairedLowProfile28B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowWidthRun25B5Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
def raw := trimStage Profile28B7.data 25 8 4 WidthRun25B5.result
def mask : Nat := (eval% MaskColumns.widthMask "PGG@f<g)GPeGzH}:#rM2ty;|ohNxNo:<BqwCTb@f0GqsvmuGGvxHRlO!Nk63GvP#^X(9D;Y(qJwu{N;42(J*2$C&m`o#!<R)ei#NYpgkW^qJ$2z>!{XG`!H2JJmSC*PVnWX{Gn$>4BIrG?t<*|o<}i%nr$As^)z~~6P*s:lo90dDEJB@r_?wpJ&=emXsOT`x>Q&N0y}5CUPA=}$FcyxhmspSPReuo)$$fqz&ma^Xm27d4K?QzY;tLn9J1uPw$eia!I)bLPuy)n~H&aXQ&L&C0+g8l^#q<F_:Az5Fwn=r*VeAGd*^8Isz<i0ODB&Y97:6LFH0*+N?pfz*Cn8@>a`P:(w2#Un&Yivus2rd01@A;l;X^RRdqo(Q_+}E!Sin|EgKDjxG>vrY82Kz4@4)qAHc^v4vO2o%5OE+0A7abcy+wFkpSabT918$>t<oxpwEoeCHo%#0)?)!B?QCfs@E=38#CNq}Jt$oRJ5Ke<(#ODH<3:++BQHPE_PQmClkChL&y1")
def result := mkRes 25 mask raw
theorem ok : Ok 25 mask raw := ok_of 25 mask raw (hf := M (M (M (M (M (M (K mask raw 0 1) (K mask raw 1 1)) (K mask raw 2 2)) (K mask raw 4 1)) (K mask raw 5 1)) (K mask raw 6 1)) (K mask raw 7 2))
end Alias29.PairLite.Tape.P1.Compact.WidthRun25B4
