import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
def s : Setup := ⟨64,16,1,122362323676743858473291740,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~nZT}jCaD$E`>H~*&<VkDggWOywC~&2lc])vX$AAcw?~2Zb3Zs<bHG|9A~$*q[JQ.@.Fbm5J~$et)Oyi7$Fta0[~?N]<C.7yzTomu~h#ALl4^Rw,`~$<F5s)ot)]~$B'rw.iq~_MUZ,"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "'0u&<L*`zQ_Azb;dXSV*$3+*n%L=]~$%^Hc1EGcg?al`.OqQJ*9l4s`rs3Z~%[V?hnK0TUg,?%VFd4J%Ug62gqi3~$|o'y=<>0/l#S0#&=ww#tNerPCt~j](X(wyN)QWWb]]RTbDMt`Tr@~5i#((txEbB/OiB?{Lo^ig+q5~&8rH$z0(+8+qM<6?PzyY:Zy~K<E2z0JA[&K>TZ873I%2y~'.OAq4qrsL0B,nVmNdz8~Ar}%+A5Pg0Hhl)^Lz<~$tm4`T}DVF6I0i,rC~+;Z2Ez34)8?xf4F~~~~~"
private def l0 : List Nat := eval% b90List "$2Mr0N#wA3d[$q~'1x,T$eaOh:nVl~+=MKf_tQy0@._h~E|o[Ee{PN4<tX;~&=JfoJ`xg/weSX~+bu=1`&JH4kp:w~(bQN1b<tDl#KU(~+6:WgiS1;_l$0;~cBf|4V>zEcy#R~[4CaY_@z4%p)V~~~~~~~"
private def z1 : List Nat := eval% b90List "=}rUm(k`0{T)0&d>,X$9~GuqBE{d<G.7'QBin6+J.~:([v85NZY+'4uBUVHcoe~*y&shM'3[5lEE>U'5f,i~$qPMnrn63b`3Cs2l|V{o~>HNQ&<_@0>OMaz1]=DH~%wEOK|(]:[@5:=m#m8u~7rK.{c/4L%49@Dy,C,~}ouXts}gRJi9|^^;P~%YpiVXOj}%+TS):/?~%sacLwXk{ts6.g0X~31y&s@lmt]{Ywi~`Ua[yzZ^zY?h~$uc#WBy.=Yk~&eKz@cSOU~'M=+uI%~%NPs_"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "f_g%U`HAan*BNoU<#80t+)nK7>$~,MZt(W51^.hJyUS;C:qEU&P5}KB~9z?Y?}<[8^y7vWW<vD_&vr&#p'~0)cXgxIfTsqU*uK],4|VRwL**~&CMbUiT/)l$'Ycff9XL%7G1g~WmZ1GZFx0q*er[xIGiZ/0>~)5iWD75KlXnPPLgS=Wf@$~SzW2gMgNP[yLy]UM+qV~&.Qb:[nNXtm/rO?yP8~18g:D]<S)5VM^^,L~~~~~~~"
private def l1 : List Nat := eval% b90List "&@PXvJ>h+.1=m)t~&`'<H&[/`$4bD*s~%ZP5k)IVp:yx<zI~%2b>HZu:niVQlNd~%*J70=GXP0ji5TH~$;fCI+N#SQ@4jNt~$$7xp=jgxg:Oy,@~$*GBYDPb#wEzYcU~EsTq]q^L)68b]x~,U03H^Q.VE^)f%~~~~~~~"
private def z2 : List Nat := eval% b90List "%Ntit)r0O%Bdv(gTI=+:~$Bf8F+Xb:H)=_6fS|XRX~9@:3hHIZOPt'_rBoA}J~'IMq5IY?6JLR+VwS+DU~nSan5.Tyrf[/;+[t%9~,re2Ya,AJ?J:n[36KE~wLC&o&$v@Ir5}]*Wq~(BH3K:xJa6r>i?@Qj~8B)9px70@fw6*$DB~QKDJw<J*NW[E%nC~Nzdq.,LVW0$P2d~%_t6XQaH#[<|I~.{.`CXyh:}6~Dh56aLp4^~h&.P`Rh~y2o?I~Tw/"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List ")%S+OrZdbC9)vhr`}Ws.HZc(7@~i<9Uvj?N;zW<+Dqm020h90t4I~%*w+xGQ$jBk'N2>'6*`Q6O;iq~$;0K1PA`[jvl)_@i]YZ#U].`~EcW8:9jZ,+$a]r[GJraU3k~)>&LNQ1A;MvkW=|4q$a3f~ll&[NO>nBm[),T#g8TQ~)`a?|lk]O:e(]d12Wq~M2a%>`as>`g`.0ft~${I1Q]D}/+GhVP1~~~~~~~"
private def l2 : List Nat := eval% b90List "(G'1{B]6^ouMH#b~)4SwrzPydJX{%&g~'|<4x[|tXRm^x99~&bXRWiCtY]RR@tG~&R`Lu,y?nfQ'AhX~%Q@U,{TvLc|YdG7~$ds#=IZ#=E5H5Ma~z3(.&U'l6$]JCs~9d>5^[sgMoTm}O~9/7Gm/K[A<H}p~~~~~~~"
private def z3 : List Nat := eval% b90List "%DVup=;}qH<8`5Z0`ID~pm#XHi/+'mDFY$nV^z~)9{adVx:|F.:KojvSg~Shk#X(&S6Y]@u)8hd~*,g[ic_AC5cS)>60X~wsXtqinVm>Y]g7@C~*iZeG'x[1%Kj;H|l~QZLUp)Z&S^ZjonP~%1U1bMQyl0ZgnT/~'ODPEppJv3jYCo~'%KWA%t6J?(+)~:BhZq(Y{6mv~$&[ne+Iuon~&/7^C2c`~)JTIJ?~+.cl~'i"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "Pi@xr_=unIzToc4vt8q$@)y9~))Mjjgp7m2yH0%m?2(eEjXM:~5)D#)?)o0bu|X'^[CM#8D_3~.`Y&yFxTf0>aWeP^oG<P|]~&@8<{0C`Fl9'QMf}(kEkr~]wl7Yz>@/]d_Vqf:lZO~*S%c{>y)_cT0EZ3Zp4~e/TEZ=v*rkfBN:Cj~'Ah:z[,r)n]84NV~~~~~~~~"
private def l3 : List Nat := eval% b90List "(jG0EKmqqd7'fSD~)>T=({zL;'vXI$>~'a;JqPQBsd+&x6y~&=XgG1gthPAs3f3~%u>.#}>5>=(XpHi~%%^g8jbD.'_%S9]~$$RNe@kICH[;ABt~HtbHPBaWlT,_NR~Fq1;i,'7<$h0E~$kIY{9Ga[6T.~~~~~~~"
private def z4 : List Nat := eval% b90List "u.yu}3ctY^0fElxEG~8;M#GZ*n7i.x,&_N]~$2G5`d9O(RhSZ+a5}~(6VB{J[H&^_SrM]K~biDyVtK_y&uNWQN~,`B1DRq$+G']]m]~$f)dwd>np_^@z`E~M#gye<52#&.A)7~VP7xN?2(rdOI]~HZwF}NW/y}w5~E#SM=F`pBf.~%(NV={H@zz~+U|>4ry/~=hwvUV~Y.)z~h4~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "&}=+&U:aRcvUcP1_BT;Ga0%~TPRw2IO65lOb5I5g:^Y|?S~$S_#2`#pk9$8%d]l/*sw,n~yq4MZ^((FmN9$LE2q5q'~>3C4fZJh]UPJARt]9&s~(#Bm#OUduE.+ENauWT~_C}j5]uKHr*Ns8*E~(.vfsbu9N`(I}ez~~~~~~~~~"
private def l4 : List Nat := eval% b90List "(/ef4r30aN1$0(;~'Q+y02_l&7JDozs~&8p<`OId2Mg)]UK~&Df't2Nf9BL|y9V~$x)4fl#n88/3bc@~$*uAn^&pN]'b@bJ~Ic9xHZzEI}gE^|~QDOSle#aY?'[/~&7a?90|qQmT<~2j|R{(u;Dm~~~~~~~"
private def z5 : List Nat := eval% b90List "6[N,@x0a`,6G8%Rj~')mUNybrSPOB&>K&~8dB+giRPNoQkC7v~&yb};I26r,+RcLm~$}MHs;sWD}<2+to~$+XKq/j<4fTrA^y~IhyOOgB3f#<%wY~QfA6d.Z0`lO:{~'[V:C}=L^kx>~&=sV0o?+Pc=~%zXOQ88+tQ~4Lyu)okA~iBP]C)~%?Ypv~'hj~+~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end WarmCore.Intake.Light.Stream.Stream64Q16
