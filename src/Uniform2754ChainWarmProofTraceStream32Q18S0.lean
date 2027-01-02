import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,18,1,9900206370836513681627255,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~*[ZEc_.<RD.EH~LeWi'tUX1q'$~(,bNHDmj$FiG8~1{u*KhWivXx0Y~,FL}N4:/d|5'4~h/$E|?IRYtv*~&2r1GY<N.Js~,ASLL/5$F~57wi^0$~2}8AQ"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "0='v>w3%}jjYvfDN&ylMQ>=nfB}eO~'Nq.p0%'6]%o#4`XQ^y`vgWUP3M]0~5)C==o%TCDd;v:O:}_04CAgSl1IA~>#p(L>q*[#=tk{S6(XA$)5bp5$D~:L)S0ZDMX[GFQG,GRmGEe@`j*$~1%=BwVBPDkzw|BP74Oy80HG>v~(Re%rBx5ANocp0H0ChG8qw7(~$kVok<aKyW5|oJZAf{BkFAG~L_u5D)^R^kx]&J}XB>dDd~+:b@x(B`(R9/_uZ1.})o~$B[U,F`ggrqYiR'|4Yp~3[n_I1&P1&)Zzaf)x~$[z1J>e9ht;]^9m]~/l3t9nNW6Chwr0~~~~~"
def low0 : List Nat := eval% b90List "Jb0)m{*}5c^zc~~~<^T^h:XXW:rRH~$@)}1G=e8Mvtn%~Tp9'q'L/bLX7g~X]w8^go4&*}f,~2Af$XD&a)&>'e~ByOM&[`a/{gi>~5+#/UARG@G%5|~~~~~~~~~"
def wild1 : List Nat := eval% b90List "hSn}l*;z@5AJ_KQ#{6Vy~$5f364bzLU#<jvh82rm=i~p=%Q#sy3PjJQt@{@x[dn~C8CL':tUnw7O;J8&|V2n~+L$pDUGatyA%v4`>S@[j~$Uz{Hpe4v'MU<Kowk>8a~5kR_nO@SOH+}<(#SD5'~$UV|/^#0N}5s3X^^qCg~*qsn@U*E,Coa}ul|IO~:aM]o>%h>*V>XaAYB~>uxkf{MH([qQs9b]~$xdM@a9jYmG@S/X~,j}@85U$Z9<:0~JDzU[vIl%+3~$=`Ze7Nhfb~%oSoeA}U~'BVPm5~'/QK~$q"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
