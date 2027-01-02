import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Basic

/-! Exact incoming numerators for the width-32, load-29 retained
tariffs. RetainedContact2752 §6 takes a maximum over a window starting
at j+1, which need not align with any block. Store P at its original
scale of 32 per unit, using one 16-bit field per date, earliest first.
The script generators/DatedDifference2752.py checks all
fields against the reference dates. The comparison of the physical
incoming prices with P is a separate obligation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
set_option autoImplicit false

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def b89 (s : String) : Nat :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 59 then v - 37 else if v < 92 then v - 38 else v - 39
    acc * 88 + d) 0

private def decB89List (s : String) : List Nat :=
  if s == "" then [] else (s.splitOn ",").map b89

private def readDate : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1, z, base, prev =>
    let w := match (z >>> 1) % 4 with | 0 => 1 | 1 => 3 | 2 => 6 | _ => 12
    let r := (z >>> 3) % (1 <<< w)
    let mag := r/2 + 1
    let inc := if z%2 == 0 then 0 else if r%2 == 0 then mag else 65536-mag
    let d := (prev+inc)%65536
    let tail := z >>> (if z%2 == 0 then 1 else 3+w)
    (base+d)%65536 + 65536 * readDate n tail (base >>> 16) d

private def decodeDate (z base : Nat) : Nat := readDate 46 z base 0

private def prices1 : List Nat := eval% List.zipWith decodeDate (decB89List "$m4z@Oaz1a=T4L.1c)/pfbk%xx'PzDT/R{R&B8CZ{%a|'$KTlW8y0<a#INpO:o,,6av'vQ6Xp/`Tg/Ub<:*Xrvr=|IU~Nl}&X5E62<giQCA<5}+PE$)Pye$/5,,K{a=|G(j0E)*3Y4h$p&[vCEIK`T2/9X{JNKUx@]Fzw^GyG[q>b.tZ]V,,+pL{:0<+sjiQrI|sK5)Q3l4[1$mhEz=%Qrwy9{%&Z.d{:Sp'fc~YF)6S+,,$LAr*1%ATY6fzW=0|Y<E^x`_+}6>Lo?`la%g`v6/$(bveE4(LGwPRF,$a~FY[CW.{q$M`N0}5e=pxBwX#[G<*6MZr9}VlN'<xb8cz_,*ugc/*YB90|64ral:LRLo&kL}9WC3NTn1c&h8:NHk1^c.z&onbjog,)b|&@qe~M4j`<f@C[MBji0j#uwfrY]wf[7`SO?Pz=aVf4g#,2nSe+W3HO4QO:8F(][g%&:^hiFYJ?2NwnK$yEo%*W^@yRC4pZ['Ys:*>,$jQYE={2Q6o=Uh'#j$nTcK^[%8=3v7A86mVreV.5Y['w?qrKo,inJ0>~ZFxp/Za<5_It.C6kSR[hPJ4O%~e`z|[eK'nAF[~PT~Pb9bh5#,@lzCrq6Ft%.?zTVTUPNhdqFODOOQvU~2DC>xs>y'zR'k2b_,+E(9M00T}R@$[J^pfvV91md+`BBD=N?jWPB.T5)0FwAx|&`_Kl3[T>#,%+_M*0*5N@NUi]X5=sGMJePVqH|5D6+K^BubSUBx2W2]fb+g,$LFJt]s1s}4@XyC]|&a?%im>qc]Q~4&pnc|Y@81@&GCr.x@5NG>JcF,Gb.QiYdr274fo+CnoRnFMi=h#4&7n0cht5<QiVB?=(?BFav>,&zQ.Xe0wI%k|6lk'=='>{*^q5)dr#Z#%Xf4Haf`_TUjH6/7iEd=##,5jyutIV:8eNR8RNU=jSiy_V5ZB$=@WP3*Xsa/1SgQsn`)Cb_,Cvr1ls|i3`hw}_Gfp%4@&e4okb{m}M+~9k'bU^9YqVRa7rp.Rz_,'5}_omKND5ilu*#d[9B:&.E91N{6WN##.rmp]xb<`nVG6QF#,&{teIsC)O/Yf~*9A+nLGt5TmSvGvzERwXI=^=3u*Fd#^InI^sV'z_,[HaJY#I:1zM~C>#brW~4}M&s|J1TW+uK]o$p|x8jPD2rF#,$Ej}{vc~V3wUL<M&8N3Fyn]rP6{$:&UdV6>gQ9O@sU8+P[O~6Zto,[^C6Ko0Gu&(07ofas_`D{*>t71n%g]H]i3p<N7T>0xRr%w,&iJ9Q%^2j2$]fo]MB2HOxQy>JZJb:$_uL)Ns$ze_>L6K'ffO_g,32mSi}*a#W1(|htZSyWF<MR:7L+D#GNe<?^XbV&m|B^I76kF,))n1)b?xQ{w|/))'(b2AvZ_1b#csY>l.DmT#e0(a9sqY:xdQ+g,@jD6jRuOcADLvTgQpT=meJ#)ZW]v00?IWHGDT?|t==o0@5,8uOv~QR8>tXfM{o.%g#dH]2|@?c<<q#[SKgyg*]rTWFpmsF,QR:C&Ou[~m(6z&0'>&$xr7`p*k161xm&(lRef'Jk6]3:7w,:ZFy6XhI*v`8@:6~Lt:1Ig8Oy8gcEOLz3g==08J}T~9k#}V,O0$^nAX?ead.JmNgplv3W#>HyzTvlr5A/Y/1pBMQ|rF#,)ia5T'l%ZWD0$/S*4[8%lZ+16cB{+([mm8i?h+K3JUb+g,HrPCF$`~$Sp9geZi|~YI(|%tqOzHh)lRrYI[0{tcu75,%%<.i3Nhp@)rm}SLb~c~m5NO{?Ju4[4e<x^V~1x?Me>#,5FRMdT95>]}l1SxX|$sD)`Br+RH.ov.FJ7lv|M^xN,d<Xyzr]k$oW9(R+PEQ+{A'pR_6>#$zMJp~~7UTdRcF,8N#HB+t>Y]d0>#8/yIg5Ebn56sR7FXg0JM5&1glP5,3x0Nsx&l9+w|b~Z$*N>k}/Sk4wn}azV^B04a`1owg,?]9.><R+:`oIPL4}`6H:k(gNmTOtk04lGGA$nr$5#,][t:a?qCP0@ZpdhrU'HR@<ut=[XWAdGzE30Zo56_g,%bFQR6@Z'i^rOFbs[:wX8zvKXR6o4u+qQKt@Ri5,)PMkW]FzsZ`K8PQw1/%3L<}ll}jA*0s_>d6CWM>,$yDnPaxqHkXu&$GA6=Nt&)]pGIn7C.d@?*jU^Hw,.kK3VKY6(mg/3.fe^FYjyyFFpgJ`9jYp4w?[nq|+,%@[2G87qQ?BF3]sK'oiw^E.K[QH)Y]Z(=0?#5(+,%Z+~7Z'D)A~#*~pAmN*@@Gj^ra%N.dF`jf'h%_#,%_FOMflW3(T6[[c{o:8f}I?=zZ'NXk_'|4pGN,%f.8MDP9_O^Jt&&TWy)JCIWQG~^3v?I@&DmV,$8CP#@.HfxoM0ZxyM)l{W{~du~GoBVG_YO&d+,$@y%Axn+dm8fO~@D69C*5B|?r^XU^F{+H5,UHwh0n_JyWwj9WP{|L767Vp0k&T+{@q+|t+,+V(d7t{ihgUdA$}CQFIo{.Gh6Br~_y4>,?OxfZuu4_w3FDAxnNQs7.Jv~%w]XN9wBF,3`n&ArH04d6P/%{h7V)}stR0ioGTg(+,$]'4>X59k6_]|rd^0/x:fB[8}S$.`_g,p9okXoGgv<S[0W+ViQa&YfEZf6q5,)`h.C=+7*5%WQ8m:Xt`eNO1f5>5(+,$$Ah~</Xw`<tpbFk+3Ens&>__<V,{PK2y*C*uS%_WC8VgK14uqH#i@w,0u&9^6+VNhaj4Blv9gP7S3Sp:o,(=k3o/ph23tl#9=c2wdVrDPzF#,%Vjni<$Dl<)Cb5goO9^TWQ)ON,bdr)Esenc+JyOaw_g'h5.>BF,&X.BZ=|V+:[4Opp*<~U^M##,T*`>oy)2f:bI^gpA(>lna5,[##u4|H:I3wW[{{[}&9F,>&y**$3pT?}LP]K*^6q5") (List.replicate 72 0)
def datedRow1 (j : Nat) (b : Bool) : Nat := prices1.getD (2*j+b.toNat) 0

private def prices2 : List Nat := eval% List.zipWith decodeDate (decB89List "$_j@=>wPo4ks3#=U>,,/A}j'Bi$0:ZG=vmV,,4&AyU41L6$PTNFMcmDV,,$j/d&AxRo3npUZA~~75,,%L35GjM)T[H|P)E2ypH5,37jd]|r5(7?Z76Vg#,Yoj8N4KS}8Ig:@P5#,%L~ysYOMpp+vseyw,M+GcixoL?^g>_FTV,>Q+(P&oWPjR0X|o,&G:xg44]OkY'gv[+,$Vv0^aqlG#j~W/w,VHbtD7SQn3x'PA_,+8Qq]XXtt/OA&_,I'{GM?EZ'<mf3I&_,+?Kjs?wvPLztz_,$.{LEiZ6FV*_^yM>,G_i[x>J4QJd^sF,$UcLT0{C#Wr#Ko#,)%<_QDsBbbXbo0_,D&+I|ej)$5NK~WIRF,{GRVXPVtL.BB|k%w,19oX~h3:D2{KZ3V,Li~Khdi2pB~Eaw,v=_JN.$p|@ueRARF,0{.5whHW(oZ+g,&[Y&gN$ObVxE<HIpN,Gb<`JEwL5JCFZF,&Ij5Ghf@3#$k1d+,6EYb~#Qn*4p$/w,5p>L*}*^'%l{{F,6D5Fz%^xcM>(Vg,SY}Z>NoBxUO5g,6D7WkCBv&G+>ZF,>*rcS(FP_F&LV,=qM6)[fsqxN=>,2f=eb?R6OL1@5,Fn{{L[pYv'3V,$Z7R3&I%I*M[+,'HH~Jp/eD8/:o,'IAB8B:Kw4h4I_,&tz(BAHj>50_,nKDDVc&vl[jQX5,&tzJ(U*f?%5#,'wfDkzn_+sd(+#,f5*zk1P%K41F,hj8V2C[cm'F#,(_JejaBP}*>,?7n+NP|H=aw,$Yg6GW$lk9j4>,%'UdaT'1jI_#,)D*#Llh(t%5,XFbegJuYn[+,(`oB=nLQ2z_,+I)YGR4C%5,$%tL2H?YEgNg,$4c%6.9BkNg#,(`OF=VUR7S+,GZ@CT#_m[o,G`A0t**X5#,o#QBbZlo#,$Y<+m)b#5a5,7%^9DL(8Fg,7%^9DL(8Fg,$MgH#F<*U>,$MgH#F<*U>,$RQ_,$RQ_") prices1
def datedRow2 (j : Nat) (b : Bool) : Nat := prices2.getD (2*j+b.toNat) 0

private def prices3 : List Nat := eval% List.zipWith decodeDate (decB89List "&hIreOmqs0tC`O*lrX:Vg,,Lxg_6Az8BUKIr?ZWf>,,%EJ6a>r@uQ3Qny*/S+,,B=8AInktmQ2rZ8C]Nr_,,pI/2QmLeor|Kwa|o,%ekbz]te1rB2a)]q5#,hT+oJFpH@hglgkPq5,M^1.L)6iTN{u=D[o,M#%#(rJT*I9t=6jn)V,)nO<{<B(^N>?}>g,'(()5[t@8xk%%nJ%Ydo,$ay4P[Cv6mzW[A@/5,[xZ<NXgRkZwTL$Fr_,%4AUYwI`TJ*gNg,&qzy8oJIAyxkTV#,)05]FrD>Be#:%M>,+1<npi#kPwaR#f^ON,6oVD8}3(0bsc5Cto,u9Nmrw*:9(O(I'9aeV,&Tuu|tTUhBN+GY_,$bO>@pECO_XX*Gk@5,7I)1DQG|y/x>G1iw,%FuENhx{[zRF0q|MON,6HVaJBZUnb_|z_,)oKG4&BJ)+trGSo,$Yr'P7HJst3E>lo,&U0rmqFa3hJjA4>,qyvaz`jcZ(:jRF,Jo|Zf%I2d*_C@nmV,&3C91kc<[_HGmyw,W(el$ZND]gP6Z{F,I<gTP)uqRviSto,G2gBdjwMAe~(8_,7FB3b1tj'vCo,$cH*L1G9&It@+C+,Er=Lh_9hbQ&_,%w_N9_Cku%5lo,FlI/ufuf&^75,&)yb{2djDSBF#,0x9tQV5F<0zj_,@gt@j6a4dCNTV,S(La5cuYKi5,&8oIqlr7rYp5g,$T')8HYUp$/w,+dBu='`7vz8vU>,&2EB=$XemP5,pDfu)h46s``N,<'rt1pKT^1F,$Qkl%}:DqwI4>,${[Q=%HB)o(o,%EDoL_'5eGN#,$~)ow^$r'a5#,:^&Zev95wa5,$~8Krk$9Fl%5,E(y|RI/]t+,&2tCNWhA~ON,5m23j#C2Vg,%kPQ&4iRTV#,*d3Xre6L2+,l^'I&CRqXw,+.3oT&~)n>,55NDaLV.l+,$_#}`E5*1F,6mZ%y1@2+#,~`~4kfy|o,$MgH#F<*U>,$RQ_,$RQ_") prices2
def datedRow3 (j : Nat) (b : Bool) : Nat := prices3.getD (2*j+b.toNat) 0

private def prices4 : List Nat := eval% List.zipWith decodeDate (decB89List "'eoIcM/n^{>_&Pfet+,,2e`^}h_Aat<GlxS$5Ng,,$?m8c*[>vGR~{`cZ.Nlo,,($x%CD34~d:a+A$2W)yw,,$H'2Cz2I{D(+'b&v(R9F,_]R4RPd9r8Z0?3TDz4>,%2W]~Vv%B?hYSg'/en>,$8XIdkRDwbwK.X5<P5,`+w:wBl*ok>8F_`wg,&2h0^LP@~/'jh<V,')qkTh|LOmII'jZWN,$/gSzE>%&R[T?B+g,I_sD16#_DDF@p+##,A?{V19}d(z(]~I_,+w]g2?]v#sx5/.wg,V(g^T@lBi6`5g,7Fb{]v3RJu.4#$qw,%DHf&FwSGNWYv>,4L(7xTisOYr?1iw,+L2_@RqcgMs5Hw,J}msEYqcaP]*26<V,.G$j%~l@m@?7*mV,$2Gq{+VBC[3M%9Q_,VLg5G._DoS}V#,&sbz%$Jv}~7<RWN,)AU4BI4GB'L6L2+,A$7w3|mj)_DnTP5,I)9[X$>b31N5a5,jHz0~8RFcTcr.N,Ta7EqLpu9c1d+,>*bJp`+_bipH5,'KVEZf.ktu*>,K4|}x_)QUlmJC+#,[D1[4mjbT9~>#,I&kwxhsl$]kV0_,Uhg]2bRN]Mp}V,)boXPBV+_(I:+,+8G?ErtE#R3V,IN3n.VtpPw3$N,2%Ut~?Xp62>a5,)(IEW2'leS~[+,0yL2Au8{mplE>,>:]vb'aO=}w##,9#=#K&0&I{og,$7{=Pyho8g_N~>,%?TO8bRS=pN#,C>lkWOS:60y5#,'Y(qZ1a6XMU>,$.H^hQLZ^fI_,pDFn?@8Dx+TV,QisV$4S_+g#,(_^dJ]9Q}yw,XLV>4YAjhl+,/{/hRL~KCK+,'iQJkn}5TV,0A__U]s{nI_,E1L^hMD`<V,$L*Z1fT4JKo,''YJ=%#?`N,K9tR/cpz.N,+v@$O)2olo,$Y<+m)b#5a5,$I|l:(K#r_,7%^9DL(8Fg,$MgH#F<*U>,$MgH#F<*U>,$RQ_,$RQ_") prices3
def datedRow4 (j : Nat) (b : Bool) : Nat := prices4.getD (2*j+b.toNat) 0

private def prices5 : List Nat := eval% List.zipWith decodeDate (decB89List "({>D^JvMdc0~N/~&.N,,$8=1Ep`1*@ITo55J9F,,]vg{|90/2kOH.SRk8X5,,$5HwkWUo:uCBNM0z:+,,$4drKJEmzf}I2zWnON,/QJmIb8oX&O}xPu][o,1|=[ABQ)?dd:yHCPw,Y:D#OaDT{RDc4sF,njT'yTA8#>lt*fy5,%mwzL.&o6mRQ95xN,)PCtOB&zULR+gIEI_,$TX=LGm}L9sjlPw,/Sq/qvY20&Jr+*X~1F,1D7E?ZHqhDxezdo,r6:c>}0<D7nu7w,$C288KU=6Y>n1F,h@gN?HJRg>Se`(HeV,+KC&c$?pNU8|to,py_H:>bS>xDjYcQ_,nnre8+H9?&7HEZ@5,&XOilgr[_IrPqjNCto,$:$<3/7/qcgEO]$N,4L/)ezL@l~/_$qw,&9C|Z50OKY^75,l^NpHoZrFF/xqw,3_0)IWluI^fy5,Jo|Zf>P:Sk%NeT2+,1=QpvA%^uUBzmV#,8u%<?t>](Ac^An[+,6Ivi([O$tif>lo,+>uC'*2GLkpB+g,1<J0x@UQSyq^|]V,%D=)C@<Y{]28uP5,TCrF?@hsABF=>,Y%HCmv3%SwOq_g,HlbMMPPF^p0d%5,7UectvtuhbHG5g,%upRddva[$j:+,%4ap]xNa9YL8do,FtD^ePYi8f1F,&9@dOO*S_&w(o,/[bHf}afOt$GH5,%`NLX1?}.5{E75,)al^.(ZX8*xwg,+LV6I2+@)2to,+8c^%?2{m?So,pDftj5k<|9Ko,Fo(5W_e*e'F#,0A8n/2fNd]V,5J/M#sqzkeJF,%EDoL_'5eGN#,0H(s?#[A'{F,ESv&4tV}P5,:VfY|e.?cF#,>&0Wrf%hcF#,(_N8JPl#S8_,e0tz#m8h<V,%p|s5<B$^)V,GZ@CT#_m[o,eCu(p|/WY_,+.3oT&~)n>,+.3oT&~)n>,$_#}`E5*1F,$_#}`E5*1F,~`~4kfy|o,~`~4kfy|o,$RQ_,$RQ_") prices4
def datedRow5 (j : Nat) (b : Bool) : Nat := prices5.getD (2*j+b.toNat) 0

private def prices8 : List Nat := eval% List.zipWith decodeDate (decB89List "`i50q=3t?$RT|i&)rQ2Dx+s7+Bog,,)NldeJ.{+k4g+MzdS4|LYmRI8O}V,,&N:7fL]=6$&?}XR+L#JC4jPUM3PUON,,@2DPhF0g[eF~@W7qTf7'+6Z%b6`N,,nv=3'#L.64IT%Frw*Q]6+/Og3$N,$(N7u}2%azwt6{'ba@z$bRjdo,)UCmM`CQ:3I]CdN_yd0y/<[$J=mV,*yuB/]x*?]GNC:9*<Y2l56N,&`bwOm*kfB9^z>5&+(h)U8rcQ_,+%jWL3Z2Gy[>$_r$AoFFrv>,1Eh|'0+&ukq@1U39a@Z}P2U$So,*Z/:?jJxTK|=Xdh]b<uJF,%:fzFlCYcnP&V7fgUxBo^fK:Tt+,cgxyD0EIkSuy/TI8O|41F,+%jWQ4$)M}SF40d=fd:{9^>,`J^v5y~TV~{D*6e{a5#,%x(m7z3m0k{_}ZEZ|E<j8jFg,$v%WBLr9w#?ks=@vwwm[o,%x(egUh[(O{[uH`e)}d1]{9F,%[aUZjk*`tsQR.Xruj@w,@(a}l?w]Zeu9ZZNDvNW1oqA_,BEqd3%w?|m2)Eop+P'F,&RX~=a61mPwp/iN)a=<[%DV#,+F55&IGVstndV(Qb$3:o#,+u){leIPyj6/btI~/qz3+(o,**{LwOdVM|?4=E5dX'F,45:))V'+(CZ?~'lP0=Fg#,'C30&>:E3&%jq:YQ*[+,%[WdDD4I8)Ht3QS^nwC+,$9E(va:00p{A[[NXS+,&Ko]iY|aXvJ1)2=/yw#,(:}+@hBFOmFFTZamhN,0dp+ss>v&fu#<)~iYNHw,.Whn3kDf]#kGfuU2cF,*eo9Tj3aZD~zUVG|=[+,rzmzI/hk9D+@.R_.l+,*xTDquW0sVH#0HEKsQ_,%|<CO%df8GSd%()?So,*FnbmoJ&e9sJ%w>zcQ_,8gMi:qT#}ro8PxE8RF,$%FX6/X7K4Zj(Pf{~>#,MOdXImXADMYm+1Tp/w,NUow$R+i'jbHN7lc+g,2Jl<w>zGHDBXCOw~>,()oMYM5[qQP|H4kd+,$Ed5Cg@L4ehga+&sF#,/'vHjgDA_aPjM@vgg,D==0LZ[LJAwmfo.<V,7xat7nTT]%G<Qh<V,PcdgaFGTy`MmBE75,[rSLo/e7{(71mDV,&Lo9rR(Ma[BNqVTV,&6Es)G&48evjHXw,)JH=W8[@Kj@QKi5,%DJk9yq(^LpyXw,{vGd}Ex:WYVaM>,]*s?h]PB..Lb_,MDtT+Cll%<GZKo,)2$Jr.q?awMy5,$94gakI?pXVXS+,L2[(s}q#i9Q_,&EMa*rkO)zNHw,&*l$9t~py+C+,(0z8]rNhc)DV,&*IArZ{WakF,&JU|5HL/mhN,'YpN,'YpN") prices5
def datedRow8 (j : Nat) (b : Bool) : Nat := prices8.getD (2*j+b.toNat) 0

private def prices13 : List Nat := eval% List.zipWith decodeDate (decB89List "%p*W<79z..uila*rW*e7K@%H1nr8$AV&LV,,$gWn=(~wXasKDn%ttGv&Lz5UU%^}'3Bhsiw,,%G<*P*G5?6:#ozCJ=Gy>(|1fPj'%0ieK2o,,%G<)v_auC#&~@LsVH8+p^dfM&Ui3OpW.Y_,,8%#bu:Ln3~5BS.:*09z?imYLU6hBD_)*#g,'%D|SaK&MHW^}fPpFFJuujBO%e>g,L0khs6W%3lgwSoDrkiLk{8e%v{5Ak6hVg#,%H#6x]$&?YAJ#noyLmb1N2lVE>=>,+~99Xog?i*Nh`RS}'.O87471vDX?clo#,$v/3Lg?~^GD<yYV:(SwvZgCI:+,%Rq'zIDKj#3/Z]:=W_ncy]6Sw?UyxBF,BfDIIbhQZWcG>5mIE#*6r/kF,$(e_F>`1[ErVjF>/_[Af1Eey]hy?<V,&Z`Zd_N7A4nR6w9Q%cK9'SPw,+S&w5<mTEOxM1wnmW1s8c=$Lzdho##,/ODp49mY0s8v)%W^ft&w>1T$N,+}m5pMn.x(uMM<bO<q#K~`_?=Co,*])Kbx+XdYW}v3wSTu$'X4Z6N#,d/TN9#Xq+//rSs>K&KS($i7rRF,+$R^}QOJ9<:7&zuW8y|g>ZF,kB|DnJyf?%A%_4NiaS>jqd~)V,u}|GBlrF/z%zRqPYRSJ{ny5,T{_u<~X6hHa*JY'9JTswGw~>,&YztW<ih~s2ioKxsrBDz>?/w,$(X4N9#GE0:S2I>O4.ZO5k6}V,=NO75%^JmEB3k<gd&e2kF=>,U2EIYqM6iXb.KC?]>(4F1{F,+)~M$lB@d`o##&>OgY.5Ng,%POEsQM=lGelL<]Cjfx[6<V,7a(L@F:emOkO##_:l'dto,'+%r~*|1PS*.l'rx.R$.(+,$9[ZZ~Uc#GU(D<Zn(Z'{jdo,5N#ih/`6B<^[oI=l5~5>ZF,2X@x?_[lSRQIM@.e}E:So#,'.q]c[`O$d*Hc*=Li~:i|o,]?>Y>L}=aTTMnDVG2Z%l2o,$%v=.Z]XqwR#z>)tR1KIj_,5/xq2`6{~KA0CXl3$.7CPw,eGz$sMw?it&auZGvprVr_,RD$mZ*bT8dpCM'RJ9(ngg,CUJr~sVED3VVlz7>6N,6cYlPM'pO%(mpu=m$&j_,$xiz@3bPShI3Dzz6Dc{F,?ah$wwh?H|nw(q$82qw#,$[>tOD&:Y8MV3T>4ifCo,*gpShUQ/:9Z7qFM#daS+,6h1Ep`5pZ07Z^L6RQFg,/KT2s|sUo**mnkhy@pwg,&hK%{(j]y|[677G5g,Dz0$dZ?PZF0ak4kh.(+,+2Y8_'rgaXpOOLwTV,$On)sbTwq*82vnb8:+,$flZE'I2_fWv@iAv>,7bq>F=+z_Ku0[X'F,)ocNMA0aBo?Dgqq5,$@OpS|n.:J2[Pt]V,$5XoeBp{~+_|mb_,MsKt2CJE343c{F,$<}]9)+E9s7475,&@EyeUS'idyR@5,3wpfic`87cILV,+|d<Em.SP*=gg,).Vu$xUBVm[o,*)R=/D%{>50_,()=8oClzWH5,()=8oClzWH5,*a_g,*a_g") prices8
def datedRow13 (j : Nat) (b : Bool) : Nat := prices13.getD (2*j+b.toNat) 0

private def prices20 : List Nat := eval% List.zipWith decodeDate (decB89List "1{IKG.lv_bh8QCF]k7&yF)>N4w=f%cky.hs*I_,,VjG+BD(ki>w&osQ|Y/l#[X?B<wY%'8f=PY4>,,='DJ}pGO7/V7BA+2kJ$/]wbPMfG>PF%5=>,,$T.44:myE>oVz(XR.HoHl1>K38Se}yX^I%q5,,$'6@x}?cT5hL$lFi0XOlmsj_Ipq_xmsuaA_,$z`Fy^2oFlE.m5|W%znIyR>Tu)y60:Na|o,(lU3{`/S:bFD:Y]Mr4Rbr#czW&V=_4&:to,$tXnjY]Q5@/p$us6nJ`(hZ6$PrkN?`N,%ujm#XST{}24)UexUyhA|Vii_F9VVwOmyw,3r]C_NRA5t6MB:AcL9nnTuAO^'nl`N#,wp}(A.~4(5G[#%WeV?|K'J&O&.$M2cF,/1Nd&bWk'D6O6C]m^rF.)pW3GknO5Ng,$@Kv7g}_soz4YL^n{HX(J/xj<ba_Aj_,)TP_(*WsvOp/)ZF:X$z_Fp7K|Cz_,[eEx(XM.VwOEi/L_3ULN`>=z*7|o,8Wj1Y^jYPlPMV?A>ld{*%=+p3^aw,8OI[lk4}Q}@)%vR)/^<?=fIvj'{F,%<aWfGLsN?qO@yngv>BQeGGa|%5,&EH~^:/Gn{MnhALU_+A?VaV:i.H5,%:P2j}>Aw]/snF?39)y_Gey<`l+,'wcn5>LSZv(ADv)A]>[z>pWRZ|^sF,%=G>|mFV8?]5Q8's{<{jg}$uoZF,$2Uk_Zz9lwUaGx*@i7/]C?~8}JF,.:mX}>_`I~K?@BT~7V+`_%lHeV,']4[kI9tD+mYg~?Q4kE8<kP1JQ_,&12CH'9LPic[0hl(#clQ|&EI_,)=}PR'vE8O>j^cfAAtf8~P{@M>,$UjQHi{5j(W?`T/$H4Xf)l.4I_,?Ky:1|b./L~aJ#pn9Vw)Rfr&_,Gysq`95m[7q=I?DT]'=E=:&RF,&12ExlI~5ab~.r0Xd#ZG^Eet+,+Pf2WyLp?%Fc%Cd.[wQp^oQ.N,60m7'Wly+o8@U=&i#([?mfN0_,HSaE4aSVB+P:_smbVRS*yYdo,+h?SVeB&#b/TF4.Q'mzs~W/w,HSaE4aScpynse^zks4e+|8v>,&#M$z4>2l=HN4+jX5p@BC+#,(u@WgrFTv=.*h&?w0JtYarRF,(y+j<wv3NnSYOX$?@dCWz_#,'AeCIo^}|VBdt`0:@1OA9D2+,%i_~?fqEJ#<S0S2a}n%'+g,h>tg']*e8htZ$R6GONLmC8_,DFh7bX4tn*n|h2$Kk.~sF,F*Th3#w[F<Gczz@1.KR/w=>,>A7E3NR%|ej$Yey>{uV,.t:]+6{c_69Y+pQL#K_2wg#,>G)Ykw<tTCQ>~sHB]P5,&HwC6x<d'<~L_$iE'GhN=>,9?UO1EZ#Hjl*l'4j_#,1qbuVH'|aK0*K1yfGM75,$FZLyRX6ZmbKZ[bWwg,dxa*X(x{}/=*cyBo~#g,3|{s>.<v$bR8$?lE>,DHa>S:Q/iAx:nbJ7S+,yxK(6A(=^v'YOcuV,$$G/S@?zI1Yhjm.`N,$e6v7*e=y`^<t.qw,$dxI8cJ.5I^T[u*>,$'I/B0T}Rnnp(to,@*tbpVi2jFUnsF,HW9u7s6khAWwg,3z<4PZ$`aJ8&_,.#ug?37L*fy5,/yNCoaJ8|E#g,)f}PN?2kB%w,)f}PN?2kB%w,/hN#,/hN#") prices13
def datedRow20 (j : Nat) (b : Bool) : Nat := prices20.getD (2*j+b.toNat) 0

private def prices33 : List Nat := eval% List.zipWith decodeDate (decB89List "'{XN<LrSom['0.`XP'=K2)'`yawYj)V8$5[GPJdE>,,n2DsQ$Fa|c@4zX.1uW+r1SE>]i#r'P8$zIXk^>,,j<y/M+IIjma8{B*R?|0ZV]z]SOg2IYzd%DV#,,4up#'^Mt?K)Y5Vfda:npkv|*dF533kqs%w,,=/a5)ga#LuKC>FFtyxEJ]'=jv^2:_m8Ioa5,OBEg<oQhkkRb7JO3t+jd%HLpxMYO_a5,$'P_h~tlk+tn2g$SJ$H7ZU]l64Tk5qhuhf#g,%Y><_PoB`jvUeLw[5'15y.oPC]OY>##,G^R_[OoE~{=|m7fo>.$pECNOnc=V't(N^4>#,f*#S<YS}P*tI($NWS+U^Ok1NbN9FYWXq5,%#*C${U.IlASJLi<b0Y3D<J'j7PkRzdR9F,+#A^N7.3^6#6_aD?QGfA*Z0v#onx#o=#Ng,*zKDWPVC+_5M>4J'oyZEp@j]DR3Rcuzhl+,fYB#6SeVscKJD^#QZ#^(K^AbCl03y{B%_g,$FK2uqlANd+AYxyxZGtqt=8>Gs8=?Nlo,$(0`SAzDM6`106Kx+p5)UqK2|gzK%+[e?93V,$?p^)KN85@{cYD9Fcjt#[c+.GPOAX5,g%YmjcSj)j({E{9H81ajIZzXO|LO.M<Xw#,Q8~>'ys~)'d]Am9d^yG1(6&v$NS{5og#,(NqZ=Y^ueB.HF$izOzhqhb@sYT}}9c28_,/.>R{pXiQNLIznAwKE#opg}xq#g)S+#,$uMg6m)@]LOTGrThCieQ4_U&wdG]|P/5,$q=Znqs`~V63lh^bi8&2<T.*X'7w3Y|+,c7TWIjTOxs/9Z(ljV:16CjVjP4n6?N#,9>z[EC.xiFgBD:#=n<MsDFh@z<L<2E>,&Xdh:M#F}mx.U`Y1r?'3T|ci:&iN(o,(.jtx7Y@|iWL^3lwM8=0w??cGOCc+g,B)mO9DooANMmj_/1j)*:K&kar@k'9F,nvy'kDbe%xZEb1pY4s~ff=nFbRF,$iS9#]L<V'>JdXGag?*Phz&+Wu^aw,*[e`qi7~vL[%*iS{EoF{:.xyTJF,8A`blAkE]2`O/T[mwmLoEhxK1kiw,$64iIh6K5t8hCN^NZl4Z41jZfr&_,2'|^^?U9LjC9U_37^AZp*QM^J]P5,&>|ir2Dq}p(vHe85J:FfU[V(/GN,&=:Iw3UH}%gW=LASgzRCjEW52Y.N,DI#bB?E9s>H/rdw/UQ/d/_Ea/5,nq7pGQGZ)f6pGsg8FQ5oLbl(G/w,MT=7jsmz5(W)9RHnn7|<ga5,&mQvi{JWEP5gpMA||ZTzKT}P|o,%&cxo$_qEEwsI8>fW6g(Vg,$VYVDo6n%}%3m:GhJQg@2m+ZF,$GeCG1kCWd1LDL*HzigDJF,&ZLY{*x#32+GCnP3G@Zq1~>#,%'5u*QQ}L7s>bWpffhK+#,0hu$uS'zC44B~F)oHCyn=gg,&/^no?vB{<*BwgPv(=[+,&I9N#X1q'fQ8(3G+kih/V##,+'sd4a[U'&mlsxq=nCo,$#lyrlrPeCM2E:5'#*]q5#,7.|pd1DMh|u+I<Yo4[+,DTt#~gW>&LzkTY^n6?N#,jwvMaH2o#y6Wp6USz_,133rU]}=ljL}eYaFqq5,$<@'h{dAp{dOlf`^[+,)O5EDYKts>0'>+)Nr_,vH~tWO^F+e7:GcdE>,%]*z%uPsV6pX'Wq}*>,dBrfB1ltEsE^a/5,$F]|un@6lNZW/E)V,?aZs{xjUrg4tQ4>,QV.d*sQ$.g*Sz_,@9Ns}E2VbI@/5,::14cz|'tR&4>,5dy[LX#oj|+,5&`@k~(eR%w,8|to,8|to") prices20
def datedRow33 (j : Nat) (b : Bool) : Nat := prices33.getD (2*j+b.toNat) 0

def datedRow (e j : Nat) (b : Bool) : Nat :=
  if e = 1 then datedRow1 j b else
  if e = 2 then datedRow2 j b else
  if e = 3 then datedRow3 j b else
  if e = 4 then datedRow4 j b else
  if e = 5 then datedRow5 j b else
  if e = 8 then datedRow8 j b else
  if e = 13 then datedRow13 j b else
  if e = 20 then datedRow20 j b else
  if e = 33 then datedRow33 j b else
  0


def dated (e j : Nat) (b : Bool) (s : Nat) : Nat :=
  (datedRow e j b >>> (16*s)) % 65536

def firstWindow (p : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (firstWindow p j n) (p (j+n+1))

def firstRate (e j : Nat) (b : Bool) : Nat :=
  (firstWindow (dated e j b) j (if b then 2 else 9) + 31) / 32

theorem firstWindow_le (p : Nat → Nat) (j n s : Nat) (lo : j < s) (hi : s ≤ j+n) :
    p s ≤ firstWindow p j n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [firstWindow]
    by_cases early : s ≤ j+n
    · exact Nat.le_trans (ih early) (Nat.le_max_left _ _)
    rw [show s = j+n+1 by omega]
    exact Nat.le_max_right _ _

theorem dated_le (e j : Nat) (b : Bool) (s : Nat) (lo : j < s)
    (hi : s ≤ j + (if b then 2 else 9)) :
    dated e j b s ≤ 32 * firstRate e j b := by
  have h := firstWindow_le (dated e j b) j _ s lo hi
  unfold firstRate
  omega

#print axioms datedRow
#print axioms dated_le
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
