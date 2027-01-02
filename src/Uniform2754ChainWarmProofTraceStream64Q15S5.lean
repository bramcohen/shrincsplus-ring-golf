import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨64,15,1,84937601335907991607772120,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~&#K$ns67ZWoS$i~5qJx.N1Oo+|T{~wH118FRRbodR~0;EKIPWJPjTaB~A2Nh}t+Fuq:Fh~)rEto}7y1h`Jb~0V5|(?rFIK7~23Y{Gvrqc~*KGrikz"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "&m_|GRd%aGL[yTt6rkHq.;`l<1J$a~vU^qSvBPbqyE]<c{[;rj=a1HLW;E~%;&ajZs_mz]AO</y^Jfts+aPFhP8~$YV$*cH9f4eTNJn3:pf0$VL/X&N~W|z7/sz0AWB1OyS_<Dt'@c|P(~03oSB:yipFdA{qW(eZ4$]XvZ~%$W8Cl1uOLArUe}Yb/E&i&0~:(XOj$=vpDuvR>G<uQ8Fa~%(*8KUfL7e>D`Ek`$67^~1([kzY'28G#qW,KW:1~d=';Hw<Uyp7eNL[B~%X';GyMevSZj0)8~~~~"
private def l0 : List Nat := eval% b90List "&pM,wZQoMV0<@z~~~~*Rs4hV&Vr#iQi[~*{o*Xao24JOadV~D+fulAo3<AOjf~'p}m=jcZ;o&:5^~$XBkpjM1)ux>yD~.NNAU8v6W5(Jq~~~~~~"
private def z1 : List Nat := eval% b90List ".27k'eY^eTTa?N6+1^OE~2$vqz^Ro</^2kknRf2h9~+Z2ey/n81gudjz&E={wO~&+`H50p5Tr1|*_ify@u>~eNrlCsx_)xX40.g(tEG~.=7pwmuhz5V.sZ*VR'l~$0A$Bp@+Y}LDX;;r|Hm~*ef@jg)Nn{qmc$7c:K~FQa1y&*ekXC+c4p$c~$#r^gH#HK>h5/07@&~$,ur>}}7EA&_:Y3C~'tuu>rb%96t;QY~3OKOsdyw_[+{~E=%sC]Zkm|~OV.rekLx~>9+EOn"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "^hjtM<rJ|'}<]Au,'4pzu$j#/Hz~+1>rV^&,>3q{>]Z.s0(YZ`v0h<8~6E%HKa8M4,4}Ir2r$;H1ij'XB.~,MRF>|}({zi/cW;oq?knsgrzX~%K$]'H>v:EGKSQFC3]d#g%?l~F^PTAR};@Y^fI{]Z?8<+o^~&j5=/O6(_d8@|P/[@{gU>~>C5x1qZkNC@MHm69dW7~$Ri$(6$&VwaKZS5EKT~(cGDkHK{tTT_Ft#T~~~~~~"
private def l1 : List Nat := eval% b90List "$.dV%b7vMs]&8F'~$Czpj*@Mpsu)FK5~$eFj(2SbgrMU&R+~$WWM_TgMLNdPf+m~$(,vXS`uzv&g{iS~$4VJ=,^PlL+Rq5%~^.<S4<Y5G]nF']~H}nLQj:0<q2c';~=,Aa+oGpSPa^s]~&([|mXqA+$|wI6~~~~~~"
private def z2 : List Nat := eval% b90List "y|/Znnm=|4:rsR<{ONb~Qp|pq??Vn5?j<sEVx87~+'Xll5)sK,BSh<@,TA.~$_a`(Xts9.a{+Ocrl93~?WUAgPX$Y|]huWK4fK~&cLYf*n19}>Wd]@BqJ~BuO(7*1m(1[gQlltz~%#.I[N_4cuq8cQ95m~*ZlfN@QQA3Eob^K@~4{ybN76Xq].ayj5~3zH:NpY7AI9_7[~nk45<pDTg`cE~%g^b@ZU2<NQ~)4xwoDmM6~+OOu7.7~(CSoT"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "(.F*mOMW2mqg3ejlf2b*+]Ph}M~]>Y:3ZwB)%>[m;F8/[eQ*cQ=$~$b.Ge7%wMrMc6w4r9BOEs}DPQ~yz0#P5JPN[4AVXT6>10B(Sk~;cSL5Dm.<CvU&Sk3ZBYF7J~')LYHMp6uQ_4>?][(lK08~NE'{,JERlY+[D5*'Cy.~&U,XDeoe)U2.a8T4+v~7S#2#(Nu_H]7fe8%~o@m`&b`o>,8D(]~~~~~~"
private def l2 : List Nat := eval% b90List "&X|`eep:*8A4V1Q~&[>d]S2.oJ;@@Y>~%hm=8,e[9YoaX$;~%<n9Pnvs;h.HB{,~%@w^%P9NLPSnzOS~$Cv3$>k#{|*c_),~whm:cE^S8%]IcS~U0gc_^cIMybFy2~00FrO4C=plAPI|~+WO'.+[Cgt>h3~~~~~~"
private def z3 : List Nat := eval% b90List "sccG[M,7=W2uy}:)$H~@*.psz<zW=VGt+wH[%~%==8v>v96cT@:vHPi^~5<wG]{Wy=l@=tE5<{~%W'fkzN&xg_O}|YTR~B$=f]v5;pKC81qmG~%m_W#4.v83)QSovV~4d1aDK$o.LP*/a8~nTL^<_FPqMRNtu~$])k&zI.=f{E7l~$KVZO3=Fc${h4~)e<g{PK.^_w~:Ir(c9G{Y~Vl<hS1z~k(:%:~PJ["
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "HI7Yo[r/`HmOYmUds>Ds=:QD~'maIw8YOgXIrk^G=)VnW`[7B~1=?*xyiml}:xcL00M5A?Wq}~*l@,C`V<_&)<d9)B5&.(pJ~%:Zsu7AILtne;Er[Pq1xw~G]eM{F%@RdrqvQmVBYF~'>lW;C'Xl0]I>_EoL|~E*Qw)Bio:b26V=/j~${?`mVkeau;fJ}X~~~~~~~"
private def l3 : List Nat := eval% b90List "&k6#tDF>t7HEq2+~&U8:{aN>XWAT'y(~%UwOj@zS|[V>OLy~%RPN.%h&uZP8sOP~$n}.zNE4@1Af@Sc~$J:vxF'+M75(Vp<~dlEwmR:*7XF(C3~3a9Oz5z9A_12ip~3LI'<UmqITTa[~cFW]R6=*CW&~~~~~~"
private def z4 : List Nat := eval% b90List "A%O&^=_pgShG:8Gh$~*84[?.#UVt*aW#o)s~H?66&h.]l:`Nw/0.~$n0tP+G`e(69/lfT~:DL$WR.9Gg]vw0/~'+W=fRKn6jNl=Yr~z|olOanS;ISvDJ~5,{6OfY*P*]F}a~8ug0l%pb>b9=q~0mxe7ssZP*lv~/HxiRZWu.+h~Y8/7hrb5G~$}vFO8qw~'SmMg*~);z$~'#"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "&/+P{SLW+#;?xIV_;x^r}Q{~I'Q9#:0{jg:*r['GLqt)e1~$1N*,)<F'IY,FVu4c>Iz?l~`kTXvIT'E@hM|&nxs0n/~50LbcC)$4.s$2aMI'^v~&$`_u<EFhc(I3sYsXs~D/f68vk?()<2?6jS~%WCq?OyG?+^|YDI~~~~~~~~"
private def l4 : List Nat := eval% b90List "%pWVBg5dbT|9S2>~%T5[2w@Z*ppmt$7~%miS^;*p3(QnpVI~%7g?IE:fsC@]hv5~$R_Oc`)yO/8f6br~`;/{N)r#B`)rs?~8@3h]M(4f[ADK]~9gm`VjXH}hj{H~$EWs>Mnx1p*l~(Wfm7iRTp@~~~~~~"
private def z5 : List Nat := eval% b90List ")Q[a:6AAnK3.0[Zk~$H@fR#]6X)`feN1:~+es{h?TpPb1D&#R~%I7RF*j,hL5Q'C:~$TNbWPqlsB`0#81~`OdzLUeU@g{W2h~8B+Q&%#aBg2xys~9rq=wK')*3ypp~$pS`[%`FzKio~$,nDwGR64FN~|od:.Hbsr~'YOJqd;@~3EK_&}~Ft8+~T7~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "<(mkr>^q|Y#@@x:N}YYDa~&7$;V7;'aQv:*r']^3_7P~+u7_gq^v(Z_rRF_@]:X=~(79$IJbYBS/DF}`+,jM~$P`nM=r'Ip&4*ZcxnP~;]y5]rFTi}7nCkL'~%ZSdy;bChj+BrHO~~~~~~~~~"
private def l5 : List Nat := eval% b90List "%p'xQ9,s',}jT06~&;s]b$z^>|z]B>y~%3Yl9l?tA,@uJf|~$MY'[M%+r$Fc@qG~ndRH7A<9#;>)4+~6Ar|A.fELwJJ)b~:$oXKLT?JV5S)~$tbm^Y*US*E9~.b>DJ|di1r~OAx&H<vU~~~~~~"
def wild6 : List Nat := eval% b90List "'c(n0/I?][23Vs7~&usl2{2RkF`ORUG~%8{0XKZBCE#{j9x~$MsK6M*Z69RqGV9~neO]NG]nUQ,>yr~6Av<::spD}kc(8~:%%'gtKx@P3:T~$u`4t@#?41P.~2B;hpzXHsd~+XxVj7l`c~*]dIW|b(~GZ=t]3~$B%Cc~&&1~)~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream64Q15
