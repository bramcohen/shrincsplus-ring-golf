import Uniform2754ChainWarmProofTraceStream16Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List ",[cI5&Q7aU3[Ve>D@u)Ns+[K^t$F~$f/zV-?C56B;rr*YZkRAB]{nXU=[~'_^/XC`loN^7R=.J.CaE$%q*K1|~%m@tts?IN/8H$KZ6(QM+@6Fw,{~pSUh+IUc<gCs{`1y</Mp[rg#~1O[]rj:ef%o>Y-wx}7%0E,`~$ut|zTQqiB+EDSxf{k2rM1~3bC<-KKo]'uAt'IST=&/~$8/^&Zn:sxq@<h[qV4j~)+Qv&H471bgx7P|p;~~~~~~~~~"
def low1 : List Nat := eval% b90List "(mg1n-*5YBEEDj~)*..2_c&YMb/j<~*/$p?m']1A0G@8~*rsnG*MsnHSz+n~+,_Xqab=;8Y=iK~-R6B@T>Ta9HIM8~*oHgN(M?[o9p{f~)#;R9j%sGKiZ`0~&8NV+sJ=`]P-#E~$%,&d,6jW7%#>@~~~~~~~~~"
def wild2 : List Nat := eval% b90List "@l2}X*(s@D)x_lWF;_mh~>z/ac2v}.^;zR._BzBW?~/HPke)Ar1/9C3}'E</qq~&`24eJ)F/_5d}`tc17XL~e26M0xEG`5vIPArYg_R~+l|yn|&O{AT<YKauoa;~nThYu(q5ZF:ov9lr@F~'oM^j@{u5LG2GsrW@/~5`npXi$^YXp8jK}mS~M>o9#+eIF|voPe4#~L+F(bu&,.w}YdSg~&Fdooa<<:Q[1W^~6oa=Z`-p>e+,~$#&5)h@Kq(b~&L6V?5j8u~+l:Y,@y~2V#D@~4*o~-"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
