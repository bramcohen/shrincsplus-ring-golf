import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨16,11,1,491755605038913306535770,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "4+O[{[9V@SLv//f:yH0DoETO[][L;~)>7j^)oplAR0K;z$u^`Miot>'}EAh~=cMEjGd4JQfT)<d$h?/4>fu6r%]`~N^')uZYvP}502b*5uqSJTRzfF'i~Jj,`dS^Ho3Y{*QVX:k@DWLvd]z~:F2/Fz[zH/YZou#]Tm6k`'@%&~+gMlgRy>oJYaNlb?B.,9=bRm~%DJ{heT9N$`gOY'my+H+VbD~K$L>QrzQV3yiXb}lQ{F3H~'hE4R^1)y}T]pR4h953o~Ba3(KH|p+MQJ659|Lm~$#>:0;e`.]WlO(ozs"
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "'H4'5bc;j)s&OTizFkP~)]pp04F7%GV'0)bOhpv~'KIpHs^l0iB2V7$Uv|v~$g#EBgTreIA^^D5:KT2~KHrz^Fuk<%S45^/Yzs~)kBX[Sy^y=v><Lte9#~l>)q=1:YE`C;[Sh(f~(_R34]Kx%P'/gegC(~=L1ltOap/.IR(IJ/~eIRD4E8<)'Oz67v~gLZ?no7?HS2wr9~T`B#*{XF>'e="
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "'Z.:c5Ry%r3zO$U)#q+MYmP4DfhZ~cXSO}NU9uW>_xv6>eVF^2r?)Ni'~$VXByAbH&p4Z:PiUmQ]itkyWvBl~W1sA1i<e,]h?7>i85mJ%XqsR>~+UlaU+id'^t3i'5nU|_f?d@K~ng9bR'Bt5{NQx92h*Ti38(~'TS%5`:'u'_r:'BEDg+)O~4POwDmQ*Y7T%x(D]P.b~Ke@,n{co*{M:Pe{rz~aV9QH66Z)ZX7?ZG~~"
private def l1 : List Nat := eval% b90List "~~~~~~~~(2?B6Y'r=@I)C~$KlAFtfFZArO#~~"
private def z2 : List Nat := eval% b90List "$%<^'^NY|eYgL8nANv3~t'6{eq6kHSECWmjw8?~DY7K3D[D4gAMcrX|Ln~,MD[*K,7oom;W}p#Kf~$qFr8V1^Z3(6Bh'%@h~:=ArK${V:Tc'8[1xi~%*wQt[s3QH:>N$$ms~0%GdgjKZ/QO**Ut#~Q]g#mG|;y(;O}fp~$/t5%'WI8E8#30h~$&j/^TyeB<nmUh~}k?lapWHOSo"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "IkPrBG5:WKJN:{G[|:&bn<fU;+~'>aNxAo[?bgD/@VvjIkH{@Rbn0~.g%FxuU2?_{L/CY6G>=dhpQVU~'a0x{bP|(LV+8Z;<zSC^D0y2~yI5/YlLX'J6mdQBQtmIkq#~,}v8?P)WY0jBA<dNQAijB~hE@H7Nd3;gPY_I1o1h}~&Ed?p9?3ni[(H?|R$o~,}Hw`GC3;u?SG)sw~6^8IDIsFAbu}ra~~"
private def l2 : List Nat := eval% b90List "~~~~~%9V[n7n6B2sdL~5hYE83c$LS}U$~3cw=%`xIHN;LJ~)hQz,3MbxV`?U~$njy454Ct%9ka~~"
private def z3 : List Nat := eval% b90List "&#%8Sv4E:$gR6k7)[<~$@V:J&KbY13z@]gw+3~.aw^:*.@;[Rj$1%:X~$#Vq,9|pzfp$F%@>,~1cGi`RkyN`+C]>=e~$kvc@fLPAa+kSOeJ~2wvL9]WHp?mjBrE~zw:Hv>rg9Dzp;^~&e9[pRs;P.LU.)~,qa|/@2@*Y|J9~*E(gUaTsE#U}~*.l;9ue#Nx"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "%_]hRru2[q>g+Z=6NNa%o3u:l~@XVl6Uf5PK^v*.9GmL3fokqp~nXu&L{///9i(tS6*]&S2E0B~EDZ'6<}b7ypuOBvY6chL++~*%o)UaY0m{^enUGm1f(%*~qo)q9DS9%^an0=xRM(k~)$Y:XS[?t93+K3iQSx~?gH2WkHo?QYp=e=,~yX9/.xqVExe=5^~~~"
private def l3 : List Nat := eval% b90List ",TGv1aBaIj6.,~2S3l1k)O>jpRq~35/`A)E{Ppagh~9C]9k`vdK/7kt~RibOfeSEwv;48~^NqjIRWzGmfnu~EYrB%b,`9`D*?~1Bm1Ci1(3dmlU~qE7a+TqDyKKK~*p8%,>`LNb`~~"
private def z4 : List Nat := eval% b90List "$Be`aoW3,dq.Cg<oO~A|nz)#8o$Y%Qy?XY~$b.P8nbMK6{m6H<(~*t[8yN?A<y}m;d%~$)}adgkb'u=y4pd~1+A[iM5+Zl]cII~$S{3.Xj#^|tthS~8$9deuKk3%)[x~$0XjAq1/V}_3r~dEKUsSWCY.a~VxyIS1(iM(~UAJXZ^eX"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "5Z|NOdpgtOBl#G]3,Y9I&C<~%.RBQ7>*Ej&3Tk?g{s`ZUQE~(I0[z{m&mG)D<k@`8Fu[J,~%A0xi`4e/jXYwzG?9MCM<~M0[Aaun?=#d}UzfK9UN~'gnnhtZ|*(sw5kJ$dx~C/($eb2z/j0$$IRk~$Q_8KL%5^{17Le}~&N{5B6%XsPeDI~~~"
private def l4 : List Nat := eval% b90List "$)'&7'uT+N1|9+~$)II5w6CgYY.CL~xh>8t)<|x(V3n~fY%_zH^D=)iyp~Z^lGdW0RMk=*g~=1GZYzdffS'L?~2QT@,dVt/luuJ~%]@FTZ=/lv7G`~@RlwCvy0X]^~WT*H.uuIV~~"
private def z5 : List Nat := eval% b90List "=(JR9Oi4ng&SrMD~($G9YX3`oRj9g/C~97.aO@feh;c`]*~$HI)m%X@X:x8j/~bY&ZwLJYDoG^I~>'AGJ3X%<yPHD~2Y#$kxWi._Ge7~%]l8?Vr3JBLuR~BB|+jND>L&v~'X{M[lL/af~&b1Jv:w8J~&Uuppv5"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "$?,:0Sm/b`*i*(soD5Ej4u~1x69d6(S1@s@Jp_s8h'ZW~GYVr/Enzd*^C/t4dccqY~3>0J@8=H$j}pdbHLA|b~&&D^{j%@n0vo*1PYG:~C8#dcOEOLr*i3|w@~%>HZL2E%Zvdp5T&~*@b%}G0b+I>]q~~~~"
private def l5 : List Nat := eval% b90List "$&UKjcWG?H?G+7~|AR4Ia^&o8Cb]~$*_v$HxXY`FYlW~YeXc9sU$RvW&*~Jfepj6r(>GuRV~4[,913nL2hvMJ~%oP#VH2L6VwX8~fAV'pU=+([h~%,0|KIg%#1~&l%=098{~~"
def wild6 : List Nat := eval% b90List "(7/SAp4'n1@;ON~$ps_cD:v>yt[uH~$02St57DvTWR`R~Yv>bcD6p=BS&A~JgcHvpr'S_}]X~4[42OyosV}NTB~%oPVyh@rfsW0E~fDfYA.b?hqy~%9/4fD]('B~B5DRjlh;~<8o8HYP~;Gu(+"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream16Q11
