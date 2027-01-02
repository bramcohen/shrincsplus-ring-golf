import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨64,17,1,187294221244038542761253051,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~&H%W)K{FI*BACC~lc<m0VCA9LLJE~0SqUKLK%gYhYI~$a]?Y=v]RnM&8~$@x)F`}4Gx.2;#~+qterWe8$_Ak7~$ETS9X6*,Sm;m[~)*xt1[_&A2g&}@~*<.&hcsM^[gG/v~$'JLzP=9%3`0BZ~&5g9^$eo7(J`~*7Gla;s#^k~/Dd[zGre~/2[[a:~(1Fu"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "'NuhNl{Y?HAde#^N5J7Z>O{o&0p,'~$1>MX?6G.n=G&7fBkT}Ez0>3k;of;~&$|qsE<SF141zv_wzrl&f%sh>[pf~%JEIN[cYdsV(N*lDg]&)BP7u,V.~$%LowZoCmAOzO0NR.>sE=^UhAn~=9)O:pU07=90/f#r&aI4VI')~(#ei3|aj`GrKZqxH[*boV+'~gphUbLsgJ@3trXln3L]n%~*jq60ZYCDq.@q+$9=Nvu~dRXj,7ZS+l7KYU_l<,~'Z.&2zSQGigPxm3&j~;G7Vennju+7x`a>~~~~~~"
private def l0 : List Nat := eval% b90List "Dg9/ToU:J6pTl=~CjPz*FoopE_]?S~,cE7$ss6QK/52t~39bB>(kFV%|%OP~H@:DL3@dLHpB.@~&g;Sep2K$ZY2<b~<8J(:7M?ask%sM~$P,pi)Y+,$qSFw~&v^77WT1Y6I4D6~%YZmZw`vq<yb}J~~~~~~~~"
private def z1 : List Nat := eval% b90List "a|_t4*G_MFz(3<}C2E0;~y=r^6V3w<LrO9t/{eSOD~Wn^vO@'Tt,TI&f+S1ru(~6a$|pc4[`q,)T^#+[?p}~'E=8/}p9g6S4gT%^}rJd~c1vd4>INdHj?b]Rt?;j~)t01fmxn8bnstuZqwUX~Rm{2h^QRu9lH>]eKbX~%CTy68*L1KsDD)E)&U~)2%3d$n9lEvL2%}ch~)q:4/CC/POKqk&I:~Ml1]c&x#A$0[Y)~%6'/E)gN?MI9F~*leCRR@c+'/~88_XY?9vr~H6zl8l{~L%Q8p~8YL"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "o/OxqOe}`7[?p^v@%?Qrtr[RsPb~.v73?TqL)'6QJ;@F_I9Y(A{ftFr~=}j,v=;xo34hUXcWs/7J.3.N+b~34G'0b4f85^RF@uh^pL[@xH{}~'R@}RqdA.G1VY)Zqy+c&<fc[~pJZ1Xtv7(%c,Eiy98pCFik~,n<k8pV;gRIsIq2`&CF<V~xK7zr1XGzByALcdhd[+~)$Rf}1}iJoqNm6tIz@~@T_A%3+pf?fczQdf~~~~~~~~"
private def l1 : List Nat := eval% b90List "'`lqvtRhIW:mX]H~'d(zkJMa'9Wwo#p~'B>8I>dY&&g?HT3~&|tQYE)D2$<iDyE~&BRBc2NpBE=jkj3~%T50_ijd7XlO|wn~${%s6[RM;Q>p(%h~$4f#8>H=49dPvy,~Z9+:J{4fLHV[|)~1}S3Qk7f3*gt8g~~~~~~~~"
private def z2 : List Nat := eval% b90List "(v7yKKO5(ppb2DP.H<pn~&7NaR/w;N_pBb3JD4n6$~Wac<}nW^{|[XI2_c;(z~.jP(eEnq'[Xird^_GwX~%$K=SYRsHgmP1A[S|U3~<+r_Q..QBoCwU9U5K=~%;@VF$@8P(ZC}/uLR'~1'5C=t<X']`/O|'Yj~Ud*BTcNZrVOW6qy)~$:2f'GApsJOe6:n=~$4noaBYJSiXPxQQ~*Yx#rVi+qAf4X~IHZi?('6#wP~$U{p}PJPw+~'9N|XtT&~*yp]i%~,6Rb~'|"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "*''I>o2^iDO@1Ig:;[$2QR_fD>~w#=)]Q2`j:cQeYaoV}}4R9IdE~%Up[u4S$oNFndbpS{8f';WD6%~$]j9uQ:uPltvf9duUxBfCm<L~RwU5ew)qfmyp8*YZ}O+55T~,LY&30z$rgB8wGJ6&rDw3~$@D.=Z>?PUq@o$xR)K5,~/zuXW)*%*DcxT;dw@o~vq0[}/zwHTWNOL@<~'LY[4l=o2drjo&3~~~~~~~~"
private def l2 : List Nat := eval% b90List "+HV*5{.?$?#KM5m~+_nd_<]#>lr&`Zl~+'+<b3q_{f{><0V~)i;RBz>kd8|<kC&~'MG+}zS0v^ti{#/~&d`)'%SUyLCtP8,~%q&.F7ARiB,ZM,B~$6g+BELNy9Yx8?P~W}d`{#I$a@x2.r~T=YFvpF{S>T.m~~~~~~~~"
private def z3 : List Nat := eval% b90List "(kxke.EvRzpFyc{w7Lz~%,C'DCV:|&DTN4S+&Ns~3]EjmVG;M[<04Aa89(~$CeU4z.p8*mHIb0(a|~5zA4nC,V87urI^Tj3~%C<x4Th4U9XIgqoEX~7ZP#H41Y6u(7w8}I~$='X'{lePEk@O3/s~(HQ$@)NQ3sWM3hB~/?U&.u3ylBiU}A~.;Y1|kl.Yu[bh~g(4nq@[^xaP~&`lZn_Sim+~1djR/$v|~ILa1,k~kYfb~w3~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "ZPCOLdr)m__yx&(CZ0i'@/#`~*W%1n{%H|nJ|{E&^{yp@=BnY~9avM?bEJCG;?;Hn`=*M6,4|~2CmGC=`Eu5ZOKxPQ2O<N`V~'j'c?E4n>><e%[+C.AY1R~}E]6y3iX(})+jWKnc{I~0cJIS<&UrGt&y<hFH?~$A^/t@@k;@Go/`SO3~+k|'IF^Zwl1O0cq~~~~~~~~~"
private def l3 : List Nat := eval% b90List "+6>}sl+;/hOkLAM~*sL#0&p*tB:HlbK~+^h+)E=`k3C[2C9~((J&Y]Jo9D>`MP@~(K*grrgH2vx#<>w~%_j&)dznbIZ)gLW~$z_iOx_ly>t|eRY~ao.?*t:Q.>{Qcc~o%[`{tSSu8%u>~'9b=N.9jz]@Q~~~~~~~~"
private def z4 : List Nat := eval% b90List "%<G@#Ox#(Lsc3/b73;~Wzn/mY(}6{QE_jPtn~&%8LlvCNXYYMJ6cIa~1aWn*Dv@)wyowm)i~$kYs^3aN.Gd6]/]t~:]yK|MioySCk3Re~&nzDhFKnTdv.jkR~lYFtjE19S]d'1f~$>#c0Nf}=AU*7/~$)_,m*LaU/5NL~|2,U2EW^q7U~)?uP+.Bg}=~C=m:XvT0~$@*ou4j~&Y=gc~)kh~,~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "(&vDZ*z]Q^6}uk)83VE(3k8~cea;Gua[$M_qp$P@@`/[Ad~%$wD8{$&8Yw}8O?<s$YrN9~$ACc09[((`kD2*eLBKFKH~K(+gG}psT`y=:BsJQX6~+'WX0w$)C.hy.z}*/?~$1'OZj>eXln]qn;{.~,x*mTb11by7hEd$~~~~~~~~~~"
private def l4 : List Nat := eval% b90List "+|e9sTb+*f4w)Mw~,0X}I0Gs|_8bmx2~(N/KvykL5r@Sgj;~(]ADFoV/jOyRx9@~%aO1ZG^K9nPYEvM~%+:Vc>`z>t57OUn~V+ItH|Jm,YdLq]~$$,b]}4C;F.@@b~**a3D?DGL_o;~H<xpgpND(M~~~~~~~~"
private def z5 : List Nat := eval% b90List "ThEorVMZ=R(v7T9h~.po,Y{)i`7%gNwHX~Xr(:6oV}{HT)Dn.~*8^f6hs$i/9*8xG~%p.'LwxH){9X;w'~%..7Px3<|oFl4xz~V;tV$hOE}N'5@Y~$%,m7e0c7m1sQ#~.trSZX/:.o$?~+u}`/_{l:=7~+,XeyH;ea=~X;#AtyM.~%ux((zO~.sc1q~Ai3~_~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "MnCcOY2(C)(D$&mQHyt7_~(q.s_{(g3en'6}[3R=['z~4miWT;Oo>GEw]Aq5/9/l~/,IgjyCAVz|'eUAjhw>~&aR`mzG25s,rHv;5i.~hi`i+b7X(SAt3u&>~,/oKrXv2?IT,bW2~~~~~~~~~~~"
private def l5 : List Nat := eval% b90List "(POGlAp:`sD_[s|~(`NU*ne+>`8dpcK~)*Wu=c>zg^y<$jn~&>snQlEoM47>`Ex~$tX]NMNZY&.M,ES~aO*+965s}(Uwk=~uoi<=D^3z7Atm~+KdShQlAo#lz~`1*u=yvRx3~&Gzh4dLyc~~~~~~~~"
def wild6 : List Nat := eval% b90List "4`%}W``dw]]&{=$~+ZP%W?XN<iAi:5K~)>XVabRy)3i?MU/~&?iT,6NkzQ7.xEP~$t]<Vd`tdk'^5}f~aO?#sd<^w7NH_/~uq<+aF}:9g|bK~+T*mzaVnwP2i~$$tL#2BUFa{~o59Qd$qh^~hPM:nmu{~'t0[4&M~<8JzZ~$$_s~%l~%~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream64Q17
