import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
def s : Setup := ⟨16,12,1,590516952251468455727555,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "6=2O)B.^%BWJ@K>KD6%S&z)h}r]$4~*Jr>6EL|T)|/<cT(b`;#)j,^a^I$Y~D,tg1y16D}p&XJaDt22Y6;H`yOC&~_1a(V`q[{WH]f*S{Wd98Xo$R';a~_}6w&F8|Qe,89sXOJ|5Z:]AP,{~JfIzsqhQiJZs1sldw(vFGc4#6~5Z/3'rbC>:/72zq}V;&tNn$|~(cE^b2]_S8)%,QUE<hqd*uu~$@J3&V_e/9XOxyI0]|J=l/~7)=cAbr8}7HBm+|'GvoZ~%)A57T;ouz+j_c#qx1m~0'N<A2E+@a#tMCKO`~C{S?89w,8b^aLSD"
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List ":;UF#d_Eo_,(&P+K=p&~E^9k,fn>bMSG>%gVa=y~:ZIl`usHx{Vwf6g*7(q~+uy9dAG^z58I&#G$|A2~%<rUG5brNpyOU_I`C`L~G4m`E^<fv(8.dkym*e~'4+D&`Zk;[c^5d@zEg~Ag.E:^,UtHC|xQ'_?~$Qj[*tq1={Zdpr'n8~&qcvD1PtXm4[,'3/~'$u=&/M4W7Qy%u=~(fRIg89?v&R:L~&b||>D^eT3#"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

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
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "SDj<[YtF#7*KmItSLe,Ko=I<bb~(W0,In&>5XLVIn4I8[xeg3glg=~2<ia|Av,(p1HVo_p=w)Gs0[4#~)m<i.,[V^>Vdb{0>y}W9i;g^~$T?Uqdy_u:9Z7,yT@7r,E>,~6O<Lsf2c5j3L+'T}d9|5b~$[bzh]4Iz@'pidO;f3Dh~+a4v`|_XJoGfChG)Z>~C{^BfYC5i_od*nwT~spC.R+iL,4XttN~~~"
private def l2 : List Nat := eval% b90List "7lq;}f4>Z9;`~6/HnnBIU^<j92~,,5&|gc)?Ks}'~3jF[2sj(z^`f`~6L7O0,7O?#KG3~S<6Yb`j?$Yr's~O;6P|Y4Ki3;iv~Ad2'16*_B.*pL~+wts?)djLNRqQ~$>[@^JiSG^5XI~~~"
private def z3 : List Nat := eval% b90List "5Rt;nGalXOiFQtz)no~*iCUae|3?=FfC&KH:1~dgI[_HVEr=I86^GX'~)+9*Q$rc1vG*#)gAd~x*%_x.LvW<t^gF':~.tuLBa*rET</uiz1~$$X}nSakf,8ueT_7~(p{6VK:@Mr9FQz9~:;4MISF+O5lEb,~V8T8m.2=&FB]o~Q6@Jw&m.cr:A~{K?H_WKPVW~nwo|('u2"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "&PDOZ@'rx^g{y3I'mULrRS}A5~JlxO<7c$N>&/hpl@9:Ap%[`7~$18f_u;D8qsef{ySPO[#75zE~VbljNP;}_Vx&p*]lH[x,^Y~/ua=||[X9*.0QM/p9q<BK~$_^(6&H=h}:w|6v*:e@8~1HubR+3df5YtBGLHC%~nqH9FWe[?fg]RbMG~&1E.o3)1VX,17]Z~)bo=dRlo0Kgj2~~~"
private def l3 : List Nat := eval% b90List "hOT0dNh2VF&|a~o)Lqe1gjDh`rW~$'1;JA&VrhYaKJ~$('6sPCJ;09[HF~$9+1Il9TcjSgVv~g:GCt{;_uA{6w~PT_zRj{F8|&u@~90DL2BZ|#8b0d~&k4X/Fu/wfh:k~Gwe{?I.tR8s~~~"
private def z4 : List Nat := eval% b90List "++z,W=zLbVvq&}nDE~%(do/,RMc);gQD/.K~.RKphjJPp`G%%VcK~V.RH2?YZu+sc{Yy~)l]pYh&S>4rFt|O~tRm.&YO|eK,WPQ~*q(0$(xR1gEw4:~dF_@LJks=gJ,Z~(X3<1aniB%=6M~'E#wq]F('#rs~&`.&I}IyA;@~*$xvjH&eV~)$]w2/R"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end WarmCore.Intake.Light.Stream.Stream16Q12
