import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨64,18,16,303546076560533031818327804,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "4zy4L=YubZPh$~=+oD$<tVk1AAW~2lJ`S>HbU]L_j~(E`t6{#@#oEl#~$D7Tpv&E4g=z|~%PHM&/}wUv[tXZ~AnZyf6ldpc)[u~/hFGer&KfB'4n.~s_l/GBF?8?KLm~+1B]UN]YsIgM0C~@},p<+V1{W}45~_0R2Bhv7?LcrI~&1?0$g(=va$En'~/Q}[D:'/TFA<~DN?89j{)z=~i4h>C}Lg~$/KiW`=~$&`y]~LA"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "'naBdr]xcCqVPyZJ2&;,U|+lbr_pl~$<QTn0i&B*oilx)]Tne[O*WdK{mrR~&LFk'*%ylsE3Sfbjzny9<y91rBg]~%xZcuxEfD86j,jd^o8H@YVF_&MA~$A,B`_{Q$HWdLMwU;<rj*2}Vy^~G&Z30m[Av(YHcCWv_Fqn]9@:~*Ro8Bpv*$O&paZ)|QY1gPxD~$8S<vl.`NE4Kh.s$9&a]Vt~2%6_;%*eP4lmc_Fe94#R~$J.S}:*4/A<|gdt/)Nu~.E)1n*sP?$a/b4$Ib~aE7x8{T1lMa)a<A~~~~~~~"
private def l0 : List Nat := eval% b90List "<0qXsDC6(}x=U;~@^|dbC7)Gd5=|m~qqh>|`}b1>)Y5}~2Dwznx9?vR)&+&~?RaCuj8r>EkE}M~E8;Wu)liFG,xQ4~20'fkd@6`j?1z0~+pjs[tc>8ex$6=~5G;0Z'wn/kb+3`~,:Ln2T:W@3m51N~~~~~~~~~"
private def z1 : List Nat := eval% b90List "$P9Ivl8Y?IqZ6]$(/XA$.~%)=$NyziSCc46TM^|.D3T~$<F/EyX+5F>o})ZuCE&G9~LsD7^$FjGcyykmoBei^i~,Wc>MQ#I*=JnG7u=XAJD~$S7vS'@M$wc6&Rd($I(c~3,M<'lWmUJ1[5(EpTjV~$1ed#$g|;#D:'[w})V)~(37kc}B5J=OI'7uk&u~1U)JBN^[QU%,*Bi?|~33at0OMWL;9ONh+5~$43{&*7gDXV}jB$~)Jcw[55u_CjjR~?92p<2.YV1X~|qwF:J]@Z~%Bnb}V3]~&rt[@#~&{aq~$w"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "x4)}LTm0UY/&BMkXKSJL+WRjv&*~0OX*n4Fye.*6degje,`u+CS1AYp~BR8qecZ_o+0_A4`WEN.aV>yj)h~6q$4Q.LE)O<8(@ALU;O_xlSt(~(|rBb'^yAO:>8lOP2n[oOMn[~$6<JguuJ/wXBHw+bzZ.JZ3i~3+vJRVCicUl'Tcoo5DbDV~$V`tv1L.#jWQ7^J.+:;}~/(G3IXs#ZM'|]'r%+K~^xbZuy3jOHn5AByC~~~~~~~~~"
private def l1 : List Nat := eval% b90List "+OG4R#w%eb_8ac4~+LVkxl*o0bFF+g%~+FHcQ`H[&OG?7+E~)cGU6B2TC%r%|3S~'l&KkNc(/J.'B#l~'cuAI;XK=f;/$eY~&D(GX4q>0>h0U#@~%F>eR^(&jZ9TW>F~$,Jd+H.I[,>?u#+~4'&MS;HSha+mT0~~~~~~~~~"
private def z2 : List Nat := eval% b90List "1.DgNaK_;Gi&T;w}DcB8~*37ig1Btj:Nh2NgJ:9K}~$?Y,Lwc?77arl=g]M@}'~<LF#:.#<my`'<MD<po7~'W;X@@|6rFDx1c%@r)*~ZdEYyC?RzP9j&Dc}pt~(03y`ccR7.I_U4R'TF~A]xE<gDzvegEp3Tr*~$<#:NNGac}TQ2;@g/~%o|8hiwn8Y(PJX]q~%eJZ$yuP}jAd[b]~7m']B6F%u^[ef~$</?h)p0sisw~(^$5y;3V`f~7)6yr@LT~SOOsel~w2:2~};~%"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "+3W5Kt%iyFUX3]9d,J3v@qQdfW~$+_D:PlHZh*Kb}VsjArz(1/#V5~&,ZR%pN$Cx$Xs*9nSGv@LgC1Q~%+zp>fY':}mfiPeHX'}h6{7Q~e14Pi#Wome]q,3MI|Z}vz2~1rJuX,Ht1:A`J4MVd}:5M~%*zx$`bCz'kEj,+wR2E2~8]UK7o7R?f[CV9B8r>~$fx5&k+L1B>qxum>@~,KxVP|L}y}WMmEM~~~~~~~~~"
private def l2 : List Nat := eval% b90List "1/&yo@)N*H)#[LR~0Z/Gc}dRVO=)sV}~0w=hKjI'[ZY1_py~1$TN+P`J{GyDNXr~)opU>Ft)&'3ldT1~*O)Cad<*B=/]^)5~&Y>^'$VZ7TBD2GI~%h(*XkD&S<1r@Qx~|#x;,[1<%cC=w&~$2dR0si7=8Q?oj~~~~~~~~~"
private def z3 : List Nat := eval% b90List "17Mj1mgijw@TOEwurzq~'odWg407(lgjue@%Nn4~HF,h3RU(AD(RV*aeku~&4[AY)]phrB(sp``DF~N240#}p1YI?,PG1FM~(R/rTX=}3.?MJQ2rQ~R#3ZVQP4yDIdWri$~&#f;}Vx}A/w^KdAF~0@DYRO]r/hQz#mR~>QbQNyrb;8/nRM~<?`jJ0+85Vs6A~$}oGo6$N(q&x~/N>?ypZOjN~W5`kD7HB~$y}n*nB~'tOoX~+Q1~/~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "fiLQo<sT(R_r7sGy1Qbrxxr7~,CHrqDQ+8kEYcwQ{No]J4Le4~?:}9+(Ha*li%nUy)LT|K(0D~7&rlJ]B|@DEPCsXT0$BGoZ~)g>*>er)a@]R0169/y9%Y~$Pm#PD'IH6mU3PJ#v^O9~8hN)yHk3a[nXH}ix#M~%DrRWAbhJ`VMp0nB{~5?^J%TmCeCE7/2m~~~~~~~~~~"
private def l3 : List Nat := eval% b90List "1`bQP|ap2IA7c>m~2E52Qud10qVI@OZ~1gd](plw$wh&5;W~,sMZ>J%E^Q]9e$`~+PCa%{w+'i;.7)I~'t?D(q,>e:6)B*A~&9>co$({AO^'hqG~uQ`KZ`[3)j+@fi~$aIDyD^bl1Ra?k~,J{Jic45c'z=~~~~~~~~~"
private def z4 : List Nat := eval% b90List "(BQXZX,sclN>9A+MAe~$FqyurU,ueF=bZJXSS~*@EMHRk/]|{_6+@ff~EJrmT:QA'nM#rjXV~'?FOZ%^A*qpES]QB~YIJ&j1x1f,U[$>W~*j?<dyf%%|2eC7j~$5a_]Qj+XaVv)5V~%l+,D$@;2zWL6e~%Z3oZ+ZVHRK`[~%G_P=l$:iQBP~5X[w9l1[1@~$05R1V5]z~(*:tGSp~5>Q57~ODF~r~%~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List ")?^VwVF||hl'iuE`S>`+g?&~u:IMu$YGY2e,6/X*bMVnN'~%]6WixDMmTK}C3UTv:Ev]?~$nULasnx{;'&dt@B>:E((~^.?/ze`vdp4oK#c`TH<~0[Gj}8Bac:d*hJCdr#~$xbb{<x$xPS)VM,$S~6]Qvb<xD1K@_7Gn~~~~~~~~~~~"
private def l4 : List Nat := eval% b90List "3O9vHB>eovu27l9~3azf)|<2D1C?ZzH~.)gS<,lxE6`Tt*Y~+J1%oyeM&1k4<+B~(KT52wNbU|+.^Bm~&J(b&Ucr]oNvD{}~$.XmGy#,o%;vnEy~$w[vJDSb1@.:_y~2l:N92{uiDRJ~xO2EQ7}tV]~~~~~~~~~"
private def z5 : List Nat := eval% b90List "$AbyKbP`i}|KykrFB~>od62OLah&(9.*%Y~$LRQ9(}HKvi3'rc/~0PlVb)i0M}N)5tn~(qE,Y<mwkDd`usB~&Ng8O2OPGvCtNf,~$/%eiFm*K:0B@OM~$z18(VMbg7@K?k~<Ga'9Qxm8m9g~:G,h</9tpRP~8WumSbR{jW~$bkcI.sbw~,g;<nSE~OSv.@~$`3*~'5~%~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "Z6AfmMHY>)=K(#X^VXB_e~*hTb=a]R'%;K+NJW.r^(y~:`pi9ndrKMoask[$M1U<~3kg,D,WJa{Z79D'8p4}~(Vsk{ZH|;>1iqX&I+c~$8|imC7SBKP5cUcPc~3qrESNRH?]IZh<2~~~~~~~~~~~~"
private def l5 : List Nat := eval% b90List ",DfSJgudPYC(jPs~+eJ(<[m7`g+Zv(|~,^I?5Nt4&/>/(Q8~(47F1k9wsXG^`=E~&V7t06NJ.c8b4+r~$+4v3A5pwIm4Z)J~$^[h]8/@Xumd#T~4_YJ@t)DQRIo~$Jvdgjx;'5s~+,q/'X|uw~~~~~~~~~"
def wild6 : List Nat := eval% b90List "HH&}n<@3sS@Y+}b~3Spwl.86[Xkenuz~.,61#o,Qy,kK]V_~(6#NV;U[P(==v^>~&V?gRj'EH6No0m@~$+5M*h}EbUzpJOB~$^`^I83PoQN*AM~4uH]](_Vjt]I~%Deg.<H;W5W~%3.1KS1}>d~$}M=TJ}aS~2ZA%yVN~y&i9%~'7Uz~2F~%~%~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream64Q18
