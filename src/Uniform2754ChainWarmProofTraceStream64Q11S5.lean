import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨64,11,1,39449749443630244342284215,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~3#h8,R4QRWb.*"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "%XZ]bWBF}l+.|w,4;SE``g{%V|z}{~RviAEWFLyCq&.S$KPS,ZV,|cBK;+~$,6I8;+>7fW}O3q;UfRQ9sIqi]]L~V'4xWw[7{b@D`V3x3:NN@ZF{`U~0Az{A0W*+TulU#d|S)[emovq5~$pjt{RK)5Py|YEU@q|t'hR'&~4Ka8tnmS}VdsKKkucvJ.gv~$/1gi#}`[t5?q}yy2mbe,~'a;3Jp+{18>4cn17nw4~0g<e%eC7)Lr(p9R?|~8Y;f%7eVHzXV|W+~"
private def l0 : List Nat := eval% b90List "~~~~~~~~~?FW|6(r?{T>05~~"
private def z1 : List Nat := eval% b90List "'C&FpHP(DjFb:Pb9f5b~({l[^(977%v/d6#hzq6~&_+P_qR;l;p7,#FIm`(~$?ObV01$Z8Wn8LZNT%x~?1(vAbN*T_Uc9'y{.U~'@&4FP<T}AX5Af.dsz~NFQ38vQ`}6BB8Zh0|~&7d^9OkIs0QRTX1$h~2?u1I{P|Qh4(+4T*~Hu%cu?q,'74V0Nd~KVh>R>#>B{WRp[~H+=ELa*QlAso"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "C^@10d4hGHZEt7`ik<6hDcyp5=l~'&<$hsOw2)oosFgKO+PpW3k5jy_~*xDY<rv&Mg<u+}f&;Sgv}a=f{e~%yDr>VQJ|.8{)9kqDOIDL.wvP~R#THZJhtlWQT9m<ok?$<+yB~'fl@DA8@DrdKok(.?yM#sC~?sE?N=a07MP,W*|5B2lE~$7xb'FM0aBH9&I&42AK~&3aj+{lu+PL_0+K%]~(7^{?wN;d&c)[4X~~"
private def l1 : List Nat := eval% b90List "~Z,pT^.pJ#kI0D~~~~qjq+S@p%zI86'~&[pcLIBkOeK2oB~1B&u{]%4hL0pR/~'k%vjEgsO{3wdM~cUrA_0]@}+LCG~~"
private def z2 : List Nat := eval% b90List "F$Kj.F`U5]=Z&NqMqL~5|{WJGz'+l7,3k^YU)~%zRTUsKLwdPx;+:?cQ~XWnSy}W=^QLk|+bF:~,j*TB(G:UKFD5vPZA~$?X+[LTOQMK`fJ_K`~.vq]PGdirs0TZi#<~c{0q`;^z`wvm@z7~%ez=4d,Av$ROJ{k~)ZWq=BC+s}t)Nl~(J6zx)aq0orv5~(4l?}uQCkzx"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "%Fdqu4bo}4olc[d^WLI'I:bPQk~:|F:cFt*cL7942;o'8xQ9sw9r~[W6P`/t{zBd?+PB*4T{>UeJs~:mFKU9$X[+LM,Gh{[vvB,&%~'C;{V};AL4m{lOdB|9ckFd~O*w2_:k=,?hCKo(8JtE#~&(]tGvw>#7]I]X+zn,v~0oY]gv)?wPliU6;&.~GY_q){L^ijdaAqb~~~"
private def l2 : List Nat := eval% b90List "4$_V0_</Y}%Ix+~9X#T2egY_2hPQR~8iLga*(]{=as>6~;g9^=3%G#J+]q_~c8^QQf,7]U+?Xd~PzNnR>98}(u'9V~;{xyRwM/aK&$9K~+Iyw0;G5e5N3M?~XwG),|6bPZcx%~),hE].2aY`&}~~"
private def z3 : List Nat := eval% b90List "?l6`T_(_{8(c`q#Q6~,Q@4?2f3B?kLXNBk$~f'=Y,v2MGgqTsCdA~(;XaxN#I]%tBQQe'~kNW:VpWwX`qqDg=~,^kSmgS=d.M1*Q)~$.}N]#iQ$}22hS*~1Amw5c:*>|k<2d~lQk&vQd<mdnQ{~S+x<KAOa=JM|~I]jupwJhWZR~H9hwyv9`r"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "2']a^52@>$'A/$J:t[{.U`?[~$_>v>s;.+k6SurrLv7QYZlZ0~'4nfH3I3@y2Rb(3;`*4|8Nl~$kvWhY<@tbNAQD=M/#NUZn~Ci:gC8l<DX/{l#&.`PLQ~&`mmy]<lAX{5(g^*BMb~<+A=]+SYYc&'c.&p&~$3K}?2eK0j+yzo<L~%j>Y8PYQPJ[NFr~~~"
private def l3 : List Nat := eval% b90List "$*8GkSYvGIE;R]<~v%3^xj.B6I3{l#~$#.{r1,oo.JCeu'~Tu_5/;6YRUk:,`~WxOq_I}GLCOB+G~;({nNMN5`L4:=k~.5;y8/a}^i;r$w~$vfLU3}gu9OYOE~9*Jk+<+z}v*}~Ip6Ck?,PHa~~"
private def z4 : List Nat := eval% b90List "+|h2x/%NW7<]p[T<~%+;[r6`oF}&S2ce'~.k%94T7jt{<GShi~$#`AUn>pB&^FNfo~^=4}Cu*0g<zv<F~;hpS=ta:siO{VS~.;&ozDbGsg.E#8~$w,[cEQYd=4^PF~:O}ksHy;?^J7~&SWodd8OEVM~%q'TZRH$L{~%h>4CCKc"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "$$P]sx,dgHVd'aLX@uz'Otm~.l@+)W_{RGpvkbNVOC{BVd~?Q)bP:$@f}30BS8fJ`QH9~/eZu1XD5t_nGSs$r<i/7~%?bUy?6>iPAp<v):ZZo~;W8[cMW%)YG&{uojT~$e6w75obGD=+_nI<~(OZs93'':C1/kd~~~~"
private def l4 : List Nat := eval% b90List "uYt_].</=r/6=i~sesLvj^.HyPQZ[~yeNw/clJFiQR=X~[I,ez0|&'qGe_?~C??<vh=]&6l]8H~2=r5lFMW#LJgUp~&n51g7D4q%FOG#~U{i_J[r7v.ML~$Ys`AcPh:f8~%tY{|n.)$~~"
private def z5 : List Nat := eval% b90List "%ok0>'Y=]Lpl}I{~$ChR]_%1f.LL&^U~|_aurdrb0e*}+S~[V%6R}5rDWe]h&~C@(VoW[79mCq5D~2=wR54jG1wsC@Y~&n5XRoPB)J_lMy~V#7IbjY8}f>=~$d.`%xOpUtC~;:+$Sm?Zj~6b4[>}s@~6&SJ*V"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List ")^VHcOtvyBIs`5d)lON+1~kqbp`nU@^=sXlSpRM]_)~%%o<0PJYM2'A`0ck6NY5~rP<bu{5BrxI^7c_N]h~3CeDeO.0^JtU%9r1H~$i?VdICZx1G62A,?~*g,[+WHnx6`Q0p~~~~~"
private def l5 : List Nat := eval% b90List "wUTfKt]:SQcY}j~$%dfa#sw[nNVd7U~ce|R1V,PW4XYyM~C^jB,ns{%Lt7Ly~4)>8Cd<nc$CZ+7~%j^[k,`?i:6*^>~q>Amw(v`{Ilb~&cyF8V+3P)q~.Z#`k,m2h~7/r>s5`~~"
def wild6 : List Nat := eval% b90List "$,N.F9R(]o|u]aq~$/g{?2Hje8M,B>a~dg_uwt<N%mX)G*~CcanC&1R^V%C{f~4)KwIP%$8V&<gJ~%j^sKH^=;1cvX{~q>X(t|9%VYwW~&d6tWJ^3TLy~/?7s;Mw;^~$e;RGpwQ~$F$zuqW~$Ak?1"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream64Q11
