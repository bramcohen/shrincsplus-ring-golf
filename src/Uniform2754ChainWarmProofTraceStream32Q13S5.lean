import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨32,13,1,1550109641706555465193274,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~~/$CO1JLJ(Pdu"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "*k8m'L74P5T[5ar(e>PFzV?<m1VRV~%J,`yuREqV$IbfDl5/SHw5&Z^W`my~*bZStpG,PDcYt}@W`2+VoZ5Ky0$O~+TobpQb|'V+sv32FcQ%oq2V'aR3~('7qH772B7P4:pHBwb/e%k3Ho6~$up$eAE;;2@C]u^`5cN@Ng4`J~PbhL[ark_g53d8(_??>qfc)~+P}y)zZD;o)0$lnb`F./C]~$4Yx5`xhO2/yt]8k^DaAY~.g]F`Om0dK5S':u0v{F~jDpXXVSc3qfmu`.#D~&Gw|/8Ypz^fiKf_R~,%sq+f[;^xw(9+~"
private def l0 : List Nat := eval% b90List "~~~~~~~~~&I&wXd{Cz>qiW~~~~"
private def z1 : List Nat := eval% b90List "W*(?,=sG#D6OOYw>3%P~uA4o^VY6f*g5)1r:a7=~]DC@G;jfj:GnRN&H^b=~;:^)g,9=n]r$;Szj8DZ~):pz:'70tc^kGm[&FG|~$1>p:bC&'vu<muKAq&K~1$I^8arI[AVOMK8$Ah~$/]XgmVn_tw_U;aW<N~(_O|p5?v}UH'l1UFm~4*rW2msa8(r+Jvx:~6TMz?'@3^G;6bz:~RBNWDoRuO(2gW~j7%3tzo%*0U~Rm^g/jRD("
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "$eLe_]Uft*|a/GXXmL=$#u1=AZU5~9{6U}cXYx}K^xs).9It,d$ZkyoP~TgwR1|9Yv)+icV1e</kb%|yy_3~9[4GB%Kmz#u=6OujDpyZ[sw6L~']G'qU,v_Se;JH;9d.9eR<B2~YDW=rt'ZDTZFNZaLN'9@3:~'X^2EeVtX5ySf({w1d0kS~<P|A:f(CGC^]Kq`l>do~$'#]O}{Tv21.$GFMb?~%i/hwictgLE5W_v?~~~~"
private def l1 : List Nat := eval% b90List "~~(QZHk<^c<d#(G~)0:q0Lsp$o_':~1E/r,be+GK[3H~GAqEO8e+DB*+]~/ATP(*]LFTa4(~JaKJo2*}VWM2z~@5L0=/tC]]2w8~,`N@Mk.Zg.$mq~~~~"
private def z2 : List Nat := eval% b90List ",1Xs{W1r:.Zs_PhKdTJ~)];dYv+|$wlxr6*'@JO~%3n}zU{FEvT0sKhZW[o~Y#Oxelt@6sb8YXN5mf~.AS<6')shDCY&:GB+]~$FtM}8x3t(84tFh2AN~/[5,g>&57bprgy3q[~gx7OQ2ZR7[]W[H9j~%q?)%r>(Q{Cb'%<c~)B2<:?&zw>wfmr.~(u*8:<vaWq&B}I~4Z{}mEp@&c`I~?xTnZql^p>~9:)cygJ2"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "1PwhZ{Jqp1oYkc=NbXV7U+;D&u~$Y29Bg_<ON)[nyRFu0lKzFz>WJ~'.GlJjzy@}uSrVbYs)lBd0y94~%(5:iiTg@KN5vX/|2iD@xEo1~P(P`qD,LbwQPQyav|V8,VB~)FCv8;5ySss_g,'Get5pq~ZcA0kxsftp|'Luw$`RC~&`;,/8M8kh'}7JH8^B~3SP+m'{r[QHX{er^~QTYwi};7EB4f2g~~~~"
private def l2 : List Nat := eval% b90List "%@@6?B=6o4*|>p~%wu7CArwCH.a4?~&5]zD09lp3}8<m~&5g$>%j39plL3P~&L{B4O@u2.pwz?~$u4_AYYG}I_x%g~$J[B?rY@d3gv]F~s]lR8=6KGa>iP~?vlKk,hJL^Ns9~'f_2arxw;=''^~~~~"
private def z3 : List Nat := eval% b90List "6dr5Er[16fL5@?)u<=~*w[*G[tPPP(aqsy;@`~der>#`=;k?AN&jtuV~(zLP&<78k#qkfjqtX~ud$,??G>4l[Yj(;>~.X%PFo^Gese]kx4;~}(Pt3s6hc'J>s<x~(cB&q>E*}a;Yn5Z~9u)2_q7eU7y4wK~XRcTb7F&PygCd~PKqL[NlX|kqq~$I,h@N/7Bt)~%GRdQ|z1B~$oQ>hdF"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "$#p/'>2U2xvvit/Ac>%x[S*b1~/Ca4uJh]3ACq+&x|;sV7J>:A~B:bf6PF;GmS%y&ieZ`4Qm'K~3dKK82zapi#t[]2mn(Vx?>~&vY[{SShzn?,WnU&7P/*_~X;Hp/HCsSg`zYC5c/jl~(5Bu<WMEHlPVOUctdf~CzH94Bn8S];vt+L'~$V6{}QUay]qtT74~~~~~"
private def l3 : List Nat := eval% b90List "(FN_y9MYr:5;ih~(<qqg/KlbxdBW1~&u;hQ#J*bq<Dlo~&'JYm(|+A*Hhl[~&=Bs`=C&v?d+X1~%)6/ZhY5LF0I2<~$9=w@XOef}2UVr~QglRi?5}T'aqv~%mp(hYnDXV=p(~@$]0l>:qrQh~~~~"
private def z4 : List Nat := eval% b90List "+@>8x1dmg}04T')}q~%.f#.5zA/HO_NYRV:~.n%at[Q>6zw;Y=Q.~V]bIL=Q?_eoIg,_~)k[D0{$+Q,`fp+^~uF5Iavppqz[*{=~+UGN*Q(UoA,f3q~|n1J+#Z5%Arxc~'ZF?tZ29WieUt~'=)`CS`>s9>y~&bC7+Cj)a;o~.OY]cw4{[~5l'e12)~1_P3c"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "*3y+j:(=Y}Dt<]iRq%fW%kV~u}QB`Q5fr%drrN9r[]e3C=~%I^zXN`Vj?g%7tbO6Ii{GI~$8Km{cJS{,Sd0y$*71f</~>Wr)_2Syeq6O3F'u{[v~&s7E8dg=B#@7pfm_|h~EEt@}.>C%|Di5or{~%970]UOp[.;tXgj~)d.5OXV1ygL73~~~~~"
private def l4 : List Nat := eval% b90List "(Q,g^M+D=KNp3R~'ulI:Vm`w}@ewz~&g[0|y@25x?oTb~&3f<_[FGKT<#0/~%(O$p7V++jSeXY~$<vB72l%i1GBD2~Z*t[7>M}L+}bc~(qG8OxuaS)1IP~jT=9T&a.?Vd~%?/a'i}Y2a~~~~"
private def z5 : List Nat := eval% b90List "$p<%g:T+3USV*2Cl~F1l*x49wGG)0(CR~$^>nQy1TYZTb#w&~*|=0|TZdgq3J8L~%Ydj`%I((q}m,4~$C026v,?'>wEE#~Z`Zt)<qQkE_U$~(tffEOtdAfeJ;~w7p(9<O13'n~BES>AGUO2M~>.8zD=#P8~o3lj)<k~$HegCr~$*E8"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "W8{`u%J`X(<@q)*J?zzuZ~)P[Iwfzw_(uhqn=y}0r;P~5@cFSOp*75Zq<,@vg|z>~+n,0lI);>o`9e5_^=uz~%1Et_5V/AJn=q^=4Tk~@%C@a/1hyL'vkhep~%dJa)dwL9n[f<l)~.MeY}IV3SgRN#~~~~~~"
private def l5 : List Nat := eval% b90List "'(}%^A1K$]rGur~&H'k02={1d{cF;~%nB*Vg7RU8$4yp~%PPrE=a[2AHDel~$F2&1p)H&.q+am~[RzpulH]GSXG%~+6ZL9u_]UJO|*~$?zMh/#bP8*t~(YCRiYfFdp~4RQmE;Bp~~~~"
def wild6 : List Nat := eval% b90List "D{[]V`{Dz>S/lW~,BxFGo*F_kbS|E~&/zNc6lHhkfxPd~%QO/QN0gT+>?Mx~$F7dOYwe_%gKNS~[SQ4j3H]'BaSB~+6_`7ep%kwtV/~$@8J0+}+oH%(~)[,gG6tDMM~%KGL|/|1S~%+qtXC{c~(zq,Q[~.,vQ~*i"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream32Q13
