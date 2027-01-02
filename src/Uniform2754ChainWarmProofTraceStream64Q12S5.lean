import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨64,12,1,42623992103307373963026511,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~%pytSblarj&.7~$BVQ}):ww91V"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "%s`unZ=Z?GOU;f>a@e1?Xz_6T0zBX~ZdgG8PH$:F7Bm[+6dKr)XT/zj<y]~$C#/|l{D:;aR@mv{ZeEv*%`;ZnS<~h=SnQAH(.0`U^qAO|xlXV]wzI8~6Xl0F)*h>t#u=`hv{xL:d81IL~&4BJU*tEq*HC$0^:D8/&vq4J~Dz:|xkcz@G8<:E:15I12:_~%ccTE2a)F)%B]tUF`ScWZ~2&zh2*:SVA'emJS9`1C~W#}%sGvZokN[I>x00~$F]}xY7elb%NK$V^~$}=Z>0@:YlqToU~"
private def l0 : List Nat := eval% b90List "~~~~~~~~&$f^N]:y#IkV]T~$vddC>r'{;%>(~~~"
private def z1 : List Nat := eval% b90List ";o4$v4YTc?a>3HR|xDK~Dkc`h+;$AXrMIHA0{'i~8)`yQjd?#1>DqUKwFG@~*6&l>@TtS3v6Cu:^mOc~$aV#CBX%<LLPThj%2IL~;k{HQTl}=5&{d4+.RW~%[}27C{5Qu?g.KVp>/~5lG,[kxxBh^Ir'2.:~t7QJM^Cj5}m&9tU;~%>jzB1tUlO$|u)^l~%O1>c#<tTbp{lxS~'O<6]jZRlX[l;~&[h])fZ3g7o"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "IEE_(D%?Rn#LSb0>NLJN_Wm&>vw~'u9pMI5DJ`iL$?Z|HEe&y/W?oy,~.$GMS:&Is;xU=;$XA<tH*@t_h=~'*y644$I0MQxn?(Z<>}@NAXaa~lGLX5PV[y#ZPk2d'zp]$$UV~+EEy)A[g7.DN:c$?yz^J4D~^@n9[+vb$Tx|zA`p{XCF~&$62KaVHuT152^xw&<O~,h@Is+te)I:+DcTSr~9:HTA+a']A='N>2~~~"
private def l1 : List Nat := eval% b90List "%*#Ne5hkQAc/0m~$>ZpPAv9VA<)A*~paYA}l6x$1?$^~$aiTCK/dZEAR{>~(+ju=hQ_>y1%Jc~0ln]a^oAa0s[hk~<Srfb0#zec^4ym~/kszdI2Z#.:xM*~'^BCn3x5t|`P68~Sa6wR%(DcO6nz~~~"
private def z2 : List Nat := eval% b90List "%/hb|I2yBQD6wDI6R4Z~$/tzpone{.hmZW2a_w;~4uuNC(ZNz'$se+&/Nr~&H1[WlZVuvp_|np2pe~]KBCq{5H%37p8a/P[~*VKw4Gw(?GZ$3`4&]~d,MR4=ZNkGh(v`1H~'*B{mVwVmhKv4z#c~3T#*#F<UBg/Hp{D~Fm,pHW'ByY#{nM~CbGk4k1lycV9[~`|#B9.[7ZS%~VkJ++)P+;"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "%y7tTMnhF/014HZNxc&%;o8VUb~AGwG*bGfc7fs/FZ?2mFTobxN7~n&{;|faF]c?9/U=[;=+?tRkx~Du>lL^|1h:]U/)aS7u)JGdG~*$0,[_0r]z4eE4NwkUqvvE~s}Q0T$$%O2na)J$@g|st~)S%KA(0Iep`RW{frW{M~DfF=$=f7J(BpxoAFL~$<>:u(+,HT,6.wde~%I;aT2)D4riZfc~~~"
private def l2 : List Nat := eval% b90List "dM)ZYnN>s5/2rs~$$4FEbDX0Jj<f_%~$'k(kR8ouR+Z@mT~qPo#:cj;&HEM6`~a'@==,`;VM^J}`~][QFJ_f%seDB}Y~;a`ui}Mv(p=73{~0ozigKmIygCl#C~%P_1vun>>1yWpJ~>Sgx7<YaVXm8~~~"
private def z3 : List Nat := eval% b90List "$l?mw|EjIL|`RvR;:e~[NbG9.d)KE63=W09y~'A;a_6jmI2pb$2[>{~CYir+kHZ7fN_7V4d~'dcL8eTs:j5AKqTu~[TeI]^[[%@7ou,S~(GD3nh'5KLoY]qm~NB{8`KhB'xBUbE~&hPW8GPE*cWyaP~&)cs03tZbm_gf~%VLW(lnjtl22~'tS1mR;[Jy~'3EF,_H1"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "69DaApL&1NiWWI'Y8I(&ymbn~%7Aq%8dNAgA/y|cJV:|_|{DP~(g3k]b_dqGY:ha95[s6QBFC~%c.goVp6nc7cEu.[.f+n|n~Y7E3t*{,wv1T@P3ZGjYr~)|z$IZWQ$*i_L8<=2L6~Y8}MClKxuYIdc&Y$$~&+w59E;R^K69Ih}G~+Xevn^'Z#M?bhG~~~~"
private def l3 : List Nat := eval% b90List "$Au+R;AL;,)O[Pl~$;ux:L_M%yJ{X#o~$%UsUvJvPTs3F_Q~vd.oYVHQ&D,{<s~V$&HR4cf6NN%fS~M|hU'}GC(1M$iC~9tP&9f:TW]X1lj~$O#B8%Q<fwCE'/~mA]AcHdQucBo~$wN2(F>mR`g~~~"
private def z4 : List Nat := eval% b90List "YXwy@mWzvz/4Vrh6~0a_+qZ+;L:X3G:u#~bR9RGledWv$R01y~&k6uC7/N'jAgDFL~xI]=vv=P*N&|jv~RAgqgL6PyGJ4%`~:>]RJHu:jKT+(c~$QB+>zXM**=oE:~v3tvGX(#&D=?~9MN(NM3gsL|~6(0%PC.{o|~FQE/p8tU~AP7cmo"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "$Ex&GRd(lR$t`yGvKO@y6V7~3.1Z*P;gSaENrU%V1#Aqfa~KC.g^iez.Z[y/@L|BKo7?~6DrvX2'J#UGS7H:oBmmx~'&P&S1l%iVffw6[b0(A~RlhOAWJevn5*C}Ldq~&{47(&(N$DYhig8?~6wC[ghDAmv16OI~~~~~"
private def l4 : List Nat := eval% b90List "$:/nZwUpaxcHU92~$6<nc4%pW77Yl+P~lz<raMAi+qxd3e~l1wXVVw;e2Pzp7~PcToRTL,x}aEo0~@@W_N(X}]TymBP~%h4c,)m?aZMbQ3~$ZR3SRU|>SX2)~(fy<#vt[x'M~1`FuKbXGu~~~"
private def z5 : List Nat := eval% b90List "02se^MSM_UI/@WV~&QUPCn+NIl1I_0+~wqGA;Ao*riroyX~lX@xYO?`v2Q,01~PfgM>{w|sj<C3M~@@w`_zk/;_6xI3~%h7OLQ?f:Q**=1~$Zc/9I'C]986;~)IDOeR#L=3R~$_09[>5{A4~$FDPh6s9Y~%^dK^5M~%;J*9"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List ",J7Q23q|lP|A'i,0`>sDy~$2QJ6a@udj{VLb`AGi<Vt~&%}|`>p#BDHpyO&o[JtT~$I`l^eS=YmxfkJ58W7M~?}c9AXfC>X`sxz%J[~&_eos8deqvd@mF'O~=&aOWP2.2:D0AS~~~~~~"
private def l5 : List Nat := eval% b90List "v_M7@BRj;fUrZy~k^m7]X(ViZR$2a~j(Elc^9iF40_Bf~Z2(r=avgaIKQ#;~>+1=5pcM(&d6*L~&@]Ni{^k'URuP^~%1A{6PfYJvPg,~/,aU5x1UaR}~KWFKbYT%8~$(=$biD5~~~"
def wild6 : List Nat := eval% b90List "$2t=uCbSAEaYH[J~x48X@>FBE#l'p2~kTf?d#&G0T9UYv~Z9LsVK&)w+drl[~>+E]g&}39HWt{g~&@]p#15E(he1S$~%1BJeX8SD8$[@~//#m6@l(NPA~P;E<jVP[A~/DMKJk5b~,RPp^G|~65e)*~3UO"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream64Q12
