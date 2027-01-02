import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
def s : Setup := ⟨32,18,1,9900206370836513681627255,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~*[ZEc_.<RD.EH~LeWi'tUX1q'$~(,bNHDmj$FiG8~1{u*KhWivXx0Y~,FL}N4:/d|5'4~h/$E|?IRYtv*~&2r1GY<N.Js~,ASLL/5$F~57wi^0$~2}8AQ"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "0='v>w3%}jjYvfDN&ylMQ>=nfB}eO~'Nq.p0%'6]%o#4`XQ^y`vgWUP3M]0~5)C==o%TCDd;v:O:}_04CAgSl1IA~>#p(L>q*[#=tk{S6(XA$)5bp5$D~:L)S0ZDMX[GFQG,GRmGEe@`j*$~1%=BwVBPDkzw|BP74Oy80HG>v~(Re%rBx5ANocp0H0ChG8qw7(~$kVok<aKyW5|oJZAf{BkFAG~L_u5D)^R^kx]&J}XB>dDd~+:b@x(B`(R9/_uZ1.})o~$B[U,F`ggrqYiR'|4Yp~3[n_I1&P1&)Zzaf)x~$[z1J>e9ht;]^9m]~/l3t9nNW6Chwr0~~~~~"
private def l0 : List Nat := eval% b90List "Jb0)m{*}5c^zc~~~<^T^h:XXW:rRH~$@)}1G=e8Mvtn%~Tp9'q'L/bLX7g~X]w8^go4&*}f,~2Af$XD&a)&>'e~ByOM&[`a/{gi>~5+#/UARG@G%5|~~~~~~~~~"
private def z1 : List Nat := eval% b90List "hSn}l*;z@5AJ_KQ#{6Vy~$5f364bzLU#<jvh82rm=i~p=%Q#sy3PjJQt@{@x[dn~C8CL':tUnw7O;J8&|V2n~+L$pDUGatyA%v4`>S@[j~$Uz{Hpe4v'MU<Kowk>8a~5kR_nO@SOH+}<(#SD5'~$UV|/^#0N}5s3X^^qCg~*qsn@U*E,Coa}ul|IO~:aM]o>%h>*V>XaAYB~>uxkf{MH([qQs9b]~$xdM@a9jYmG@S/X~,j}@85U$Z9<:0~JDzU[vIl%+3~$=`Ze7Nhfb~%oSoeA}U~'BVPm5~'/QK~$q"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "&EGxc2MO9'I2dc?J1:gh$Nek7Q$K~Sco8j/:%rB1i8gEq*4.V#i=T`+U~$CZaeJm3DjV?AnmMjqQ8^b84}Kg~o'Fm?IJ4)1`xGase@e2/%{yBb~;3sU)wgYm2WmaR]m<jPGS0kO~'Wj[G&7bLXw)DTb?W1=h,JY~]90`(>p9V,kN^NxwmMyXE~(dx_fs?mkN4[[7b2+.ih~KGR}NV$2(|hX/T=#5%~%;s8*I_Vu/Id1qU|h~~~~~~~~~"
private def l1 : List Nat := eval% b90List "4tO,G7L.T69at^~8yFLyn4#@fQwcc~;Ka4GkGx$QCb<7~8^k}7bh=x[iRQB~2|MbVe,Pa7)`G;~2VNqsB:Nl;8$/>~0EutS#m=dFVL{G~+(nq=WwvWO>;X4~&d{rIadVUGHt'E~aslSuGaNQZmtX~~~~~~~~~"
private def z2 : List Nat := eval% b90List "1qm61MU]AWF61#>{4}H3~.PN}Nk1*[Z+AT[9aD@TF~&`Vt[Fc)se2q{}Lcb77N~$$kKX>z[mJHxVc;c:qJa~5hk>WCm3(PSVavo1Z%5~%GJ8F7F=#qx3.J4)zbI~8'cvg}z<@_=Kype`mt~$>gSZN*kB]WTqE<l=Z~'zINHCX?JSIpVBK2Q~/,$>[U^5IOTuYG%*~.^}P+}J7h$&5U&b~rP)}`%HsvNvm$~'{d/`kvpfloD~:*.9=TX];9~o`+_5cVN~%*zT,rI~&Zhz2~&s[~&"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end WarmCore.Intake.Light.Stream.Stream32Q18
