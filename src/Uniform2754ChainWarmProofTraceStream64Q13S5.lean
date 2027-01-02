import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨64,13,1,49891345432863634314724606,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~3m%<,qXoV)i<l~Hl(|UU$:%6c&3~5MNu8[XtMgxP~.^w..[.Xle"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "&4T,5^y/$V5[Vta>R>*j88Tt+/Xu}~d+((nI[j[/Q.W.mvfK$yn=4(E;.c~$[BnpL0=b_e/BF&@Qafg,Q{3sj{a~}5'PsVZ0e#&rDCkfuD3hXcw*+&~>|P@)?^:N}>W8fDANjH>[aPQY~(4lE17,W'r6{AGI$OUm+w,LQ~bA@ENTn6n}`YcAItE1alxh~(r8a[m3x{7HT]6kQ;]*9s~HTwzehw1Eb;lS)y553y~$qt0Z6sQ9}{th@z6x<~)$|Gt[JeI/%=@_|z~0gDL(w|Z9_Y0,b~~"
private def l0 : List Nat := eval% b90List "~~~~~~~(A5OEx?TYf{TxF~0u2OwbM,gsNjK~<^fM2n1w7;*<e~~~~"
private def z1 : List Nat := eval% b90List "$*%&n>xG>l)r8+91MoMz~$O<f+vubl'p)*1q=lN2i~v(hlJ8g5/BEahQ,fH2j~A.D+*|]oHC@Tihahp7^~)l3z;QG]g&`6F)gzkHH~$*EHh#]Hp<TE{yn:b@7~._Dy5m#^V/mr1<M:tM~m7='B/Kxgg7QQ%CTw~&ZkSO*>lthxQJsxdF~,E$_>^RNGShP8yOS~.4V|p37$,LQZ11H~?B9kXU?:,voaZ~Oo1D7o1#+aT~Cm#YOS^O>"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "O]/TwKOwNQ.K},&q7(*@dmQe)o&~(rXrI+rER+f`&r.*]d<'C[u&v<H~0J3}1nx?rlkcjyOiv_.:1*f0iH~(RdmPNH_sXCok8W$e(G*AV?Eo~$5Z^|=rZWfp&QnqXhRP3KPm@~2$f@tN:h4Y{us$82`@[:)j~$8EY{T7a^/a,j}vs*oZNU~)bl&z&)o^:|2g_W4,{;~=zNl5]DxFEexKa}+O~k6t^94fd'0H6gc1~~~~"
private def l1 : List Nat := eval% b90List "+5f@FL[#+rJBz[~.JLig8rSM}wBy+~1+SQfW3(,BIlL{~3t'3L#6%mN/9ye~8mX6kl+EM6g'J,~FUQjb|=NkPtj6{~>I3|X,'*NI]3yU~:%DJf{E2fOuH)K~*G3}Q=15{#C2*R~%B)o/`bb2vuzz7~~~~"
private def z2 : List Nat := eval% b90List "+fWBrZ+]]R9(/_?B+nj~'`W?uN?X*6S_nf/;4S]~kly|&0$xyDN%I];%k=~2F4rGac@J.*jb3,dNr~%a[vZ?+D?o|}7]{YG+~D#PzCepry>P6Edxt3~&#$aox.6rC/}k`;]@~5<rSJ}pSG6e4B){{~fcBmE20._z|2<st~$_oR?v>Ykw(I7.d~$REtPh16LULq{F~'=&l#u,Odoe0~*58zeNnYfJ~(M_gW`'s"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "&Wl[/^uD>Q=t=m$P]T4+VMB=dE~I#dgWrX,>Tls|n1hsN+zXz^{i~$(;u:Zfr^:53ht:3+(crOyM(O~R1voBf_;,W)COP8*`2@n'zn~.q[<b>Q);HMP.0U.m*]P.*~$T%%q^HbqCZ/oQwO9l[0Q~0tq]djtGIns(Gd7DlTh~p8u($I:=:fCSO5#I8~&Pe}+)]TT$n:6:#&~*fam#G|,.3s$]o~~~~"
private def l2 : List Nat := eval% b90List "$raU^#6NPyW@1JX~${M,|2+7Baxh9yN~$d//:V|;L9^1%#;~$0sg5,+kYB{lBL`~}Ubs[E0dDtSYO?~XnAY:=Bs>e1hM9~ROQ'Dfp=JRshQz~</5#J'_r0SO6l+~${ra4jD<^CQwdf~$'KsrV8wz+=L(~~~~"
private def z3 : List Nat := eval% b90List "*[)f;8,.js.ER/fxBa~%`7&=?XP**}x%DA][W~6j1QcR^/HbpPHs{]?~$UmfwVdKftt^{WQ0`~8bm6VMGp=MV%@|D]~%dl>z['%=W:)T=E'~;):0e&0`39t%2,h~$epAC9+wVeP^.8w~*Q'Oy*H_)M71Fv~1>@%a$r,][_Ab~/FoZ**R:.FcM~D=Kev*D{%a~ZZ*:S=Mi~Mig;O1"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List ";=EPj_W&P4lW3}>wyl}]_A+,~%vQ?R%t{XPuzBHl2K`d2nh8H~*e0+1Ts;Ru_um362IXTR9p#~&x7uj<](1HD56Fy]4H{u`#~zVVq^WZENjfMLK+Sn$t=~0V]L>'eG{<tv;,)5dC4~$7wYK[Dwk$5zQ*/*^@~*E6j|tuiYE52G7Uf~AVn76z4t#*9a_s~~~~~"
private def l3 : List Nat := eval% b90List "$jse}e)q#9g`h]v~%%jA>8Ixh1P6B}f~$l8B8hn?kq'/+]/~$5VI.KzRkFXZ{Mu~$'H>'n);e)m]p#K~R{+l+g]W]&]==V~98]'+<upZxv21G~'X,t5z1I'Lk4cs~%H8x9dN>+u^;Y~*(zQa*1NbEW~~~~"
private def z4 : List Nat := eval% b90List "%]J(m//bu9RdnDX[4~]Kn)qS'e[pBHxj?#~&+rm]TTR$rJH4FK6~2FzJ/RDv'QgQdL,~%i4u/R[`GxH$pX,~goo$quBjEN,uQB~;*ryk^[CF&)KgQ~'ckC'@^tftWg{D~%qg+9[1N^5nmm~$*f3DN>c7R{N~xH*33'g@+9~%_wo%<5rg~'Q]KFJe~&LuJp"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "$ot4q/3b#'KN$*a=vty:&=4~8eM2rp}v7K>D+yF0n4IDH|~[,6^rQX;Xru:p@R]FEjoO~?uu|PkOkm;]@k_Jc4H?P~)i,T(QZQ0OJNm;a>af|~|bJprWq5Kll_Lm#Qk~+M%Edn@Af1#s)0B2~Qzo?I@GE:+ewd/~~~~~~"
private def l4 : List Nat := eval% b90List "$l={(c@CwL.';]q~%4$O{*j=U]5[Lp'~$Kf22L;;Y)1M<6&~s,pm,X^.*'^lbG~[c>ep9]F<J2peB~<WV0HMufndeERo~*Ck7N1x{|sPz{d~'2%mqg9[}GQ4R~5c#e`XR]0w1~X2mOdbKq%~~~~"
private def z5 : List Nat := eval% b90List "VU/C%C|oTH4K.R1~0<Lry,.(;,Nxp)T~$x0pW)p&,5BM$K{~tY6;k8vYr47omD~[pI_m&?T`rnqi]~<Y3E'U{Afvuq$q~*CxLc@|)Hn62hm~'2snf2mj_KuNr~8x<OXJn6C|B~*hA7a/[+AF~)`aTL&8eR~6y.f'.v~D,XX$~<Z6"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "1,LL<6mv#ZK6$OV2Sdsp<~$_w0LxpwDZ0B2[K)Av>.8~'I|{KDWB;2('P9|Na<2R~%:Ov+2w>U@RIe$:i0l6~ToU,rE'HG4_]o8W)z~*0kY|z#fp>7qi$X+~Z@SN+*U7utf?'s~~~~~~~"
private def l5 : List Nat := eval% b90List "$Lvsq%lyA{A'q))~$3&t_/ni%1>W(n.~q#D#{@yhj*{iP7~bS$x++)Zt;TA^D~={oGg1{#i[b)A%~*t@jnX(vWo09dc~'{>wN;GJ_@M(F~AoMN_W*mroJ~$J*A][^=NU~'6o91U8^~~~~"
def wild6 : List Nat := eval% b90List "$o|HoUp9u<jpZz@~$CQG;2?Y+`+]LJ|~rno2=[i)1/A7@o~b],ILBy|X>QQ(G~=|0i5MN9;GF|=L~*tAJ2pq,'U6VRz~'{@OmWc,GaitO~Aun&P]F`Y|)~$bAVVwvfX/~[T`^.sCe~SgMRpMt~$R]e0R~%WwO~%#"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream64Q13
