import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨16,15,1,1615475705646789592847409,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~~~&g}R/4mJi'nEN~$JE(L?ijE1WD"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "=G?;Make^SoZw1RS9#A;}g)'];@+6~/D6O'LLN:IO@nY4pJ_pTV+oOt@|ru~]kW%|H|X*5[AzTDoE2mHdwFSyhpb~$Jjf|;#q1Sn@N<,]4`GY]5UoAgX7~$t}&]4=a?%BiE{<s{$O8rCi%d}L~$b^mHZrU3{t.F_9&b|+XPl)0bc~$+(G+9qjtAhpyy,)w88c}p_F)~Rs}H)Z8I1Mwhs/Eqg)Kf4gm~5>OP*za#+L(vq_i%Xq^mek~'u?UM81}fG#4{AUxjMv;A~$(V?fs/T1tUqQ`8ML=&e~3J6,9M#mzBNqU98Ym'~$oRtG8r3=dfR&5weI~1JPtR@J]`X|Eueu~]r*Ud;32=9hl.~"
private def l0 : List Nat := eval% b90List "~~~~~~~~~&+2rs8x+pbLuL~~~~~~"
private def z1 : List Nat := eval% b90List "+kxAKIAOe}E9K)4DCF@>~1:Ew.LZ>dHNUw2/KMNhN~+u//kVF9CCNgZ+cAY61]~&QWxtci{EK7fWI9TSpO#~u:w#ttYUHW:T]&[B@?p~1}[}f}<eC}qvGxcA7hY~$a$|SuN25,,.DLF.2Zm~0$%gbx0IRzG_CKkTY`~Zz}B.kW6>1;##TNAC~$Xoz(t$6FAgq7o]&5~$bZ0vvT#?)n{QxA6~(i4u:miaSm@hlu~21RtpE|6L(?>~;ci8uxi+J^~<?8Y}&bT~/S6oHQ"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "+q7'_EkV:9i^}wVr<<lV^L6KkgGG~$P=g#Y`0JCHPLp%&v>;pZ4t&dQUO~&eYFB[uSdLs+mj_dIGOJ2ee]}5X~$r;EcrKBFrO:KtXwbzibB^(tl]~LOCo;TJ=0I'v1y{+8#@0CtH^~)&%kMn6<YMJ+h.ASH7pO5`X~ZB/4ZJu$`gUNLz}dAcl*&~&xuawI1|gP[2:d|=c|:0~6ki>dWPxS`WO,+;>nx~er/[*K$zSAVQ6O&o~~~~~~"
private def l1 : List Nat := eval% b90List "6YyS|=14Afxm(~7`}F3wUE^5)$e~D0IkKpdhw8nv@~WoD_Rik>{Om@|~@Q)asuV@@?1|x~fc)Cqd|Q>nTCS~PdmV/XA19r71+~xgJ8r4`9OFxel~Pfq:tEi=;5WBy~0{QIUVD<O:tff~~~~~~"
private def z2 : List Nat := eval% b90List "%Xe/)<$h0Vh6cJ(]5#M(~%F+p$JlgF1Sr9U/jw9`u~$&Q:5,TmOW)>VI6E:f]]~?6iEB#/6;C&%DDuWBxe~(D6FZYo1G+4/:p68yqy~eK1j42%i2/qY::]*XV~)'Z^A?+Tq3G$l|1A>+~Fv6)p;pyqP%TwrbMm~$OyKL`7T`@olcp:)^~&A7{|@LM<J>$IU?z~&0K3[.TK%cy,$;a~2RyG2B:`Xu,/p~T4x{tgNc.NY~$7U<+()%a)~$`r9TPJg~$'t<i;"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "z<*Cv$arw7pcoEU.0g#X|kOA:_~.|'65&o;fX0COFNfaF0C+Q=%`F~B(jAo=PBZ7{=Y%mZ(]_Zt.1AM~5{TL[=hJSUe(,qtEQk%QMS&w~(@6(_1d;|Uk5ZCL6gChOQk,~{A9cUAxC8%m<55l1,H.lS~.e8w1sT8LsMo@sWEv?l:~z#;sc'uy=.60gN<9Nr~(Wh451OLpM},C1[NX~;MBc+q<}/fQS/%?~~~~~~"
private def l2 : List Nat := eval% b90List ")%b_(owj_(HA=$~)0upe;?4Zg5{9>~'bfMaPmbd]og0u~&J}e$jTDrfs)G_~'E/U'3Z#2QmD?S~&$1LO`DTbU<iM]~$k=jw[<J0kgY];~$3OCSiQ^A];KEZ~eFC{l_jG|{Rf|~+Gnp)</%gP{x`~~~~~~"
private def z3 : List Nat := eval% b90List "+uad:oxE:%H'_pm}BXV~'#5Mi`|3@oX&xviR&a2~F0J:#7`<Nc;TR'SoAU~&FSp_Yz?n&J{S/R^,+~RCt5ccV<,`x|08)%^~)*?'+Jr){d`F.GyAd~VZXx?4C;vuKTC1jn~&<B5F4%$k1eS+Fu>~0K?OF&3LV<kJ]Z?~?d_v@fyVp{]K9k~>#m[8|v78bWpo~$DCO9??WR(nB~'UvOKRJ}[)~.C{8NAdj~2@p#)q~,,az"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "*563v7$zr.mag,que#v*qFJ`F~{hW_8Wb`LOZ]k@WV#I|*sKIX~%fH[v.=LwXIFp2}blO[O@:oU~$bL.7W=)V,Da?qw[r(LMbV)~QyihF*>_mVP38<w[Ru<)t~+^,jET2A&X4sL{t&YZk,~$,B'E9[['ycsh(Fk@Vi~,#hbt5@*;7G9*I]')~Z){%PyYY8*f'f7G~%RY`OC.V6fw*Hh~~~~~~"
private def l3 : List Nat := eval% b90List ")bj_l1+;GrJNFG~)R$.;R0(As*t'6~(9Vs@AEthwT.][~&YXIU$Z<b8l8i6~';AdOvi;oL#%?V~%DF2Qfm%KH?1OF~%0bnk|h[xWe;ov~|op6rEFJ|?_'K~3;J{?ZV?l^FJ^~1Ev@]5:m'aRv~~~~~~"
private def z4 : List Nat := eval% b90List "'Mg+8D9Wh@Y#E]d+r7~$53iIR>K/L8P{UO_?F~)G+W>a8n><0GTC?R(~Cr{ScE6;cEHv64%4~'<o{b[,R4&'AnS`b~UX8M7+7UQ`U|2:R~'_A]8Z(04'7;mZ:~?]q__Xu98qW#^/~$?N+^_wAl(Bg#:~%a0e|ikdN/RS:~%E]4(`Md{E+i~/.5;cB/`KK~I9V3W.0f~yfQkxj~$@Djy~oj"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "]M;UE(YR>4KcG{ja6EGQCm^~*W3(+aR@c]@N<=KyrQxoiMa~9&#G=^aD*#&@|BQMD;p)HC~0CN_;LiTvIY6kUB}E=k.U~&V96B,0&YA}2jncIJC8=~]8f?hVTdaYRw9P*U#;~)iNom{SM;W'Z;0_x@~Wv{}J,(5V?tW]Ww~&/%j_9ko/Ur2qH~~~~~~~"
private def l4 : List Nat := eval% b90List ")ba694jjpeSXy5~)_z0uF(bITV(Mo~'P4dXFe<Gx<qDQ~'78BW7Y$KT.)R2~&)8c./')>8WG)U~%O,KRRwjSAw[7&~$,%Qg}i9`$zBs*~>FgXuIV11)N`l~=K,xUnX2qWj>~$2;q9G<|}c9~~~~~~"
private def z5 : List Nat := eval% b90List "$+:0s]4n_8?@V]Yt1~97x|uN:YRt(>Owe|~$&uYo9$L<f5]8@tA~&C9*86Bj|TzKN'c~Go;>=t/@1M$aou~)cF}A|IFYxG9j7~$P+jiqZoc;R6{}~@_`KGRXY@9w&d~F(Fj5fU,)u3y~8@Pf2&jY9:G~6'EN?v|M<,~y3%=slZI~&2Dz[{V~*3aS2~,vU~+"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "'w9yT,b,()4e[jcj[xVZ#{~_[Bm&KT(/oLh3Pf%n1.<,~$nSwSTi`4f,5w2B?8CbqK~$)J/txiR0}z}$>feS4D?~?S?dZTiX5}0v(3m*%T~'s@#}jQnyt(;@pN8X~X;i)?yD3mC8Ryrt~'6Z*s8CLf%l|MR~~~~~~~~"
private def l5 : List Nat := eval% b90List "'oZT_GZj*i'B]:~'5Y<%&Ns]2F=M8~'oD+TD|IYcY:{2~&dx}cg}pP7R^Pk~%Xk)h]j')&D%oM~$0(3[{gfbC[viA~DI*bq7nW0`]Zv~Fj#p)(D5`m>'~%6=S9Cli0;&~+yUt|4J/g~~~~~~"
def wild6 : List Nat := eval% b90List "6:}6)c:2/m`4[*Z~&c,JIz'w@$QYw1c~7F;why=Pldu8K<~'+Nhf@#;Llt,1l~%[e6yF2V;ILoD@~$0ItE&Qt`L3cn&~DL/xAs#OQq#pM~F{Tb0.gD?'Gr~%yw(yU2,}?,~$i&ZjeLl's~$VPj(io$G~*?RE(^b~<JV]g~[Ls~s~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream16Q15
