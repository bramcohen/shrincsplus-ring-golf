import Uniform2754ChainWarmProofTraceStream64Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$*7#iEMFrq^5k(fj]1#5HYr~.yijL3mg0_dGbE4{w.@mC*~BM:_ZU+x=QGF;d}'6O=>G~1q%;{A+NysS#7yUJcY_4~&>>?il*_lxOeK=FwaKq~J/yRx}}Rvp4B?a?*Z~&C&Tzgwz}@Q[J|tu~3D#<oxGP|82{M'~~~~~"
def low4 : List Nat := eval% b90List "$),egPD#C$;ufA|~$%iiDobMke]eq[/~b7`XvtU;*<N|#'~aS;gIg|Q?/$aN^~I_?}p{pcCM3eC8~;O=vfPPuyd6HT#~%EHxmM,PSL4g&R~$GvnyHRqQru7Y~(/(qYx8*GDc~/Os2}#:/m~~~"
def wild5 : List Nat := eval% b90List "-GNHVf&.Mf[*jt)~&#={FKk,J2pqh9c~k_(N9_caD[oprc~aupr;#u<1x$:MQ~Ib-c]4@HqTGs<y~;OYB.ab@sh%*Y:~%EKGv=)dAz_):X~$H*+o(A1Ube-2~(fc=%.]X^hv~$OU'hK0>D&~$;*V;VT#;~%MuOSLU~%1jvB"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
