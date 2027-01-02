import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨32,19,1,17101809867907415414443072,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~X:lLQ'Wd3'02C~(9+r/nx`^EMz?~J%Ca([Nax,i?~+L0b9o#NkjVl*~S7ro<xq{LI@JR~$Vy)fTyLd8)S4~O^[q2wq@0D[B>~%q{.WD9dy*oBH~3&0K1K@yoFI~`(Trd5X^<~$oP]nVR}~&5XSZ*~%]E*"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "1;XwmE`|pqU^Y6S#f#6oe#8o}T/k*~'zV`@nD?/Rz/Nv5o.d(JB4aD)Ovla~7PoFXLy`79DcEWUy5Tbdrt/Q1aMR~C:B''2l>d%uPk}Y5b1mI_)tNi]i~@]wzcWymli=+Nnk7Vr@1PPi*c]~5hW`W=fwF%a%OfrqZ<e)XG77a~++tf>OF|q#5dzER2Isu,$@A'~%p4X@z(JPDm*8@<Vi8*^&{(~kA]j5G^H3c?HyUMY9TN95~3c2^O%0I1*W*mtcc}@A2~%o`U7s+r(s`l+]Nt{qH~I.u=hjsX2*3GI)6.t~'IKUKVNk1r@>5+;i~I5ppxA#TmC/kEi~~~~~~"
private def l0 : List Nat := eval% b90List "M4DEwAG(OUOMK~_`/DKAn?{mh^W~$_g<kP8,:34y]{~%URQF=u$pVMg]X~Oz1'8RSH5C}|6~%>KO8f:h3LP+Rs~D$VfqWqVpMux0~$OAFQhZ%VP8cg^~1dL6'{.LdMt|3~$H&5}sx]?S[mo~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "$U;v$@ez8U}uF>vF1Xgw=~%L]+L^el[;[pYsX@Gmg|l~$f>j2+gv>]h%qgQc2Gu=B~e'XvD#gP9;N&d}&^&$hu~5BV8rKoKjEAs+OG1az9}~&6M&ud}7F}N}[v,x>?CS~HWd@?uRbm$+J_@+A}4}~&66F@ay>z|v:)adr.X2~46Ve4z$yr}fbbT]gL]~Rp{?gDbWX}uH%__%4~[siP]e>Soeyb#&W3~'QD>p)Rb#n@L;'Z~=qL*Lr5X25A4K~$@d4=i<GGGyp~'e2VuE,zZu~0xM}+o$B~>=yulX~IAv$~E,~%"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "&jB0Ul:S2=S8TxG=[aALkbYv=gIU~ZFPB*moP|_oHseMx(.0zn}ysa&Y~$WYO4e('/.7kG9$@^,z2%cbY?dl~$$vov,d3_>E^aY0MFP=.*u@)ob~B6wc|*LaSv0Z|<RzsP$)*3N<~)E_}+[vKDu}SDm%a}N<YBLH~y,0E;e]6r,I[6</Bo(Ctd~,9vyK6i]S,#K|g/sMPN4~jDk=P>9)u3.+s&Vzu5~'DVA$A<}4QE0^B,uM~~~~~~~~~~"
private def l1 : List Nat := eval% b90List "Pr)Z{.pa/JJ$Hb~Wca%mRhZDJ|'#5~GOa29ZUO4gxEAN~KH|s+^HmMj;7D*~D/Nkwp/6]TizOu~@d)JqtKnk$SwZZ~58VA7l;3m)dZK'~/iLI*/Y6R^YvW,~)RKGZomiqI`xU(~%+dpBh$RSz85<P~~~~~~~~~~"
private def z2 : List Nat := eval% b90List "A(q{H:.x)][vu>xD;P'<~:3)O3cNI[ZmI@8b9gF,}~*m}fw:C^W?evl>*.uSMV~%3yrR;nHVbtnPC7&8<Iz~Iznl3?Ys[D?TP|gw?>7~(/C'_tiP`>,'_Kqz&PN~Nt4dvD;?lR5f&MR3_Q~%j_[m[3p^cY%RRLm*,~.[2*Xt$z%T['*udSH~;m43D@UUR(+EOLOP~:|<oJ.5q^oWS>C`~%,4L`BE4`_F1oN~1`Xbh_zR*5$g~kOe.(z=sxY~&5uq$Yu0y~,wbfQmI~:nR.h~H_2~J~%"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "HAuZR94,iD%Wc>m/9q.LV(l.d'~((h{f`_UB6Q?<EAr[#OsW`ZgNF~2gUl^Kl,;y*,H#)l7xVL&,k2u~.bkV#{c``bB=>.}NybMrx@?}~&{fX=}:thDEXc`/8k7@/?:{~xFcgy3L/Q5Tpi6<bt4YAn~1jN|]_bKS/m_>IKoss+<~$b;SR}<YL]n|#Sp^+N#~2+L7>,$7Q.Ix*s:G)~{oY={bq2gD&mv*U~~~~~~~~~~"
private def l2 : List Nat := eval% b90List "n#1.k*8agNSco'~kc^<8?'=ovH<D3~hlOe/xP$M+KcO]~c7q20PdKWTJ^Xr~O4Iv*7oRxr8JZh~J]W.,n:x4asv?T~:Zfr(oJQ948awG~5sC2$F6h#l7=dn~*:Hmc0^or.(`>N~n@Dubq&@W+x(h~~~~~~~~~~"
private def z3 : List Nat := eval% b90List "ltkcZIgi&[{[T8&t^vW~CINLDK<wQ@colBKv?'<~&'X3>yKmKKn)7$G'?Bj~?)^&pEj74^X(]2}UCR~'/M>?[ykAQz`:Z|7D`~T1m5(=cnub^@*lT|,~'Q7QKKdIoosFEBq4R~=}{GExnY/t<DfjS)~$.33Bq:<'R[Z)cvM~%P^u>'j#$>E0r)%~%H#C7##^C#Xz`e~7cw+Bv*rg.<e~$Kq9'Hz/j7h~*QH&/m|uG~BS/bX%r~$)8J`0~%N0i~'$~%~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "&N6yY)+Nj92$h35_C)A8e4E])~QC)7Y9h3N72_3mPazpI_;j#(~$R>?2FJt3^/Fv<9smnglF=WL~$0*HxCx0IbW*w+i9Y/96.j<~J`F;.>I*.|YL+A9?.fMky~,E&0aTwozeGRDFEX>TJb~$XUDyYiUldoN0G^ooP@~5kqa;=:_iaD/toM(j~$d9$(em0d7Nz|,<#~,zL?Bpe:3zl8:S~~~~~~~~~~"
private def l3 : List Nat := eval% b90List "p0>v6mEvx{w]mL~i%ISZBf@nj0hPe~bMr.W+qW+EQ7Q2~i8xMq^j/*4mjma~K.9qQ'JcX`%';E~I6OT(L'AW|(+m2~BgAg#(.8/m<w0u~0GdB3SqL1zS$vh~%;lZXmhnmVemx(~tw/C*aRX^d75~~~~~~~~~~"
private def z4 : List Nat := eval% b90List "I]QUbpj<tn*^;KC4JK~.Kz<'s_n8d]e4sgs+A~_PrcKHoO*E:Agp)I5~&@%<yakwgXT^x1VGE~JHspzv_D,xmLQOc.~'|O4eJ^jb>C<b81k~Mko}06pngFxhkwE~%nINfV8>@3g*E_J~0Pg|V%47bY/|'#~;l{Pz2fYpH/Rp~:,H2lz@tRskX~%&LA`*xvTYq~1C:`WF{uJ~jCud#E:~&3D?Lw~,v&F~:z~%~%~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "C%W+?EByS{Qesi8+)c6.rnZ~'T&')@t'm5ZVgXSpt>dT%wD~1ONE>B@`O#`'kc/ptdDNLa~,qHc+Ll=rGYr$]*nt'q|w~&aCIZ)2[<w?}VJC08oXv~r=Ppp%DA|f7(BqVC66~0iY><fck?SZ#YLxhR~$Uwz8B@:]kONpX[I~.gTLR)uPEJr@yd~~~~~~~~~~~"
private def l4 : List Nat := eval% b90List "k%}p(dEQhXcyA_~y>Nz0=o5}SL,i(~p57yroF}B0+TES~PgJa6m1Bk2p{u&~Pb)3IYW+;w}+)/~Bf[p<mM+]kfl'S~1owuJf&]U>Bm1D~%*D1MU_;bSe^Zq~$@{i(/LH{J]ct~+2>)CwP|yDG~~~~~~~~~~"
private def z5 : List Nat := eval% b90List ".F_EJOjDE`}TJEbby~%I^e0?w5Q4X^W4')Z~/;os[gSOQRhpGkkS~IB=PFsU;?u,vf5U~'E@k++MRpKZ7x=V~oaW{H@CK_'ZvM8~5yYLwIv*;d^h}S~%C((SP36n|8jdi~%B?+JQZYjFAq4~%DHD?VEIwdH}~%53/(Ps#MNf~5|WswxA,6~$@_pXFwE~)qa#si~?uhn~|.~'~%~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "&,P[XgdF,A@xd53W.(G67v~LL*q6@*9;#9T0WjM.*gUB~$C7zp+u|G3`b^Tc1O2@J6~}+^|(.}*V3&gseM9X&>~DzeH,%@gomZ5@P>8Hp~*l`b<z_}|5tF:&`9N~$=ztym=fKTKmDz,C~0&m`JFZ]jlQXWM~~~~~~~~~~~~"
private def l5 : List Nat := eval% b90List "k+z:[>?BFF|'m/~^r2YaSx:b#m%j6~NEgFl|?|D(MugF~Tz8_[/kKs6rBT1~@}h'uw[WOX)Uqi~2Km0OSr&^vscq.~$z^.*lXjI9fdwx~$I)D||LJ;Fmyi~/o4WZRBkVZg~mr3Div3V8~~~~~~~~~~"
def wild6 : List Nat := eval% b90List "%<J$z2U.cU6XcZR8~PL|eW[LpLrnH73q~%Wq/cIS`LL<Y]FY~Z*.$t4mp>6W&oL~AGk5]2(].eEtmR~2P8so<eF0&?sVI~${'jqN[`tq@#g0~$KKfwvFrM`U9/~8spj2Vr`X$F~9*`RsjOnu;~7U]l|F&E6~$lHEWd*5~/kX1eO~b7%t~%l$~.~%~%~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream32Q19
