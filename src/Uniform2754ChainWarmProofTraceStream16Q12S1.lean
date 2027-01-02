import Uniform2754ChainWarmProofTraceStream16Q12S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "(SKR,PLmc3]#kwka|tc^PxY+I>'U~r>?$jNXo1iT2Oi.q`>VkmwfL(B>~$}c:/?u`6ksHcVTlSAd=00:K?&`~l=Lh4M3eH3wn&K(h*d&a0U:wC~1?J`lKe|{9=(HjSSV`)R?KtU~$M?<q0p/wp%}mLd>E,)VS?y~,AREBVFWS=.TMCg3@=r<l~LRGe{mzrYrCfe:c=pn*~$D[2j%|3{t4LbiDWtG~%h@1K_F:dRvya.|1~~~"
private def l1 : List Nat := eval% b90List "~~~~~~~(]O;eL{W`ke0&~(sps'v6yP:U6i~$vz3;'#19Kn$J~~~"
private def z2 : List Nat := eval% b90List "(`()^dpoziB661I>`jK~($oI4d):P|XwYNh=O=o~%.JPIzv$f.v[@K'iYY1~Z}(@n8?WOgX[,t5uH@~.m(Y9@Y({FLr]5wN_T~$LdHCV9P(}q|jjc{5/~02kxAvpp_F?k*A;%&~k*H/m''ng*Ep)fD#~%}5Mg?;<N[V1i[=3~)[`4ewCce5>Wo1l~)/sJ994q>{tiH`~/[H3ZK(};PJA~,pi=?#o[j/"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
