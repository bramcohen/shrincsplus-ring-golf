import BinDifferences2752

/-! `bins(0)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 0`. -/

namespace Uniform2752InteriorBandSieveBinsData0
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 0 16434 "XP6ZZnimcf77h~_4iX#=5hMo*Gynmc84ef@91bK7GzXj+6c!T{784c{6c!Q_7!no{6c!N^7!eX25f%vz76}X(2@4zv3M2^@0R|QU1sDMY903C)0Ro*H4ipm>4igp*6cQE=5`h3;fB*{z5f%;+6BrH=fdFd{77hm#2^J0q2@@C&2MH1!fB*%70DmAB2LKHL76$+U3>XIh0Sg=l009al2LJ&Ho*fPr4i*j=ga8Hr9EJc04I~a02Nnky2OI~V9TXFR0ImTP5`X}(fdIAu5`h4>0~8Sw6Mz7;fdIIG0KWhdfB*=A0LcImfdI-k6bTU%4HgL#6b%d(2@??#3>FCz6b%a&2@(?w3m6F!5epUx5flvy76}m(3<?+t5fTdu91#f$fdKng4FL%Z1{MJf4F&}k0SpNX1r`Ad4F&`j0SgQT1Q-De2?_)j0SXNU0~P@a3<U!i0SXHQ0~`Sg2?G`Z2@M7U76Azi1p*iW2@3=Q903Um0|F!g2?C%WfdM#!0X%~NI)DK_fB~R@0MCH|K!5-afB?pT0Y-uV9D)H%f&dPI02crhf&o$h6Mz9zfdI>a0a}0nC4m83g8^Xx5rO~`f&d1A05|~$5rYAAg8&x=76%Rq6Agj^d<YB{2Mz!M3<(l}0fm4841ocL0Sp*{02BfX2@!z+6o3H_fdQ3*0iXa1g8`uc34s6-g8&5p7=Zu<fdCZ*385hl7K{J_02qY;43GiK00)5q#)JXOh5^z74x%A|0n>s3)&LTL0n>m2hl2sz02G1&%>WaD0nUN}?tlT{fdB=A0pI`>gaPpY6oCN=gaO+M6bua(2^10$6AcW40pI`>f&d5t6A}@E01pBY6bpa=AAtfY0u2icfdTJ;03d?^2n7-h3kntyfdUtS00@Et83PI!5ea|-34sC|01AQtHUSd~fdE|u6Acs$7JvajfdWYZ3JZe*77r2)6bl6g76A<l2@Dbw1_gow9{>%400;#P3kebt3W5L<1ql%i6bb}^04E3v3keYn69xnYfdV#w04ak22n7iX5fTLifdWZ@0%C#y2!R4*fC5tk3knelf&dT$2@L}VfC5p005bst1%U!v0u2lXf&d7C04f0k1cCq(0Sg9#00;vN3k3v$0(XG|kAeUg0SX3!00;vN3Izj#0*?X;1OtQukpZJ4gaV0$0*!$Jmw*9ufdkco01AQw(E$__g940!0)>GBuYdt;h5!%%6oLY=f&z#D5r6@Xg94U-0d;}`rG)~Yf&dPJ089f15)lc40?2^@Re=CBfB-Xs00)BrLWBa#f&$%u1DJvW%Y*<g0TT^_0>c3j5`qH21qlrS3=|TA0?Gvq3<(kw3xWhvfCA2f0>}UifC2G?015yNfB<QN05Apt3lR(r6AFU@;DZAL0tyTZfC2b|0_=nX2LK9#0|<curGo$>fB-*(04o9s3=@I^{(%4vfdO>@5{Ls4g8&l%5sU*P1EeJm7MB15m;*Wh2Z94D01ku$E{y{@g8&tP1403%C4vJsg9AB%13>^1g9R9Z0kwevw1EROfdveL00jUPg9Af@02zV-v4H`vfdf2(0k47r-+%)>gabSR5flu91tow2`hfrmf&sMv3xNPEfdiHR4TA$Q026=%a)SdifC4Oo02G4*c7+2+f&)PU5)=!81zv#zvVa2^g9CX03W5MifdR_^3xENNg8|e76bcI#fdSNk1Hpm=T!aDF02F`&U4a4Efdk0^3V{P(f&txu15W@2fCY<#0pNfGd4d2Ag#qLN6a<0*K!O8T0uvGjfdg5D0qg<|6a|9=Uw{M!fdHg}033k<_W%ur01AKr7lZ?ffdjRG07`-YE(Zw|3lR(x1O<Qv?1BOd1Pv4e1_goxj{p;Z1G<6$J%a;`fCLW&3<U-Q1cU$%0Sps@033q@uz&<Iga8<T1eApUGJpWe0t*BNg8&SG1Q~$?!~g|^05E_6?}Pvt0Sgj^05E_Aq<{n<g9GM(1Y3Xu(18FTfdlCQrYC~~%Yy^Fga%N60queS1%U=^fd)u`0nvg08-W8`fdUkU1IK~@Gl2zeg9Gn^1F3@sYXB6425bNmfdwOh1Hpg-Fo^@nfdzAe29tmVWP=0C0271*%!32zfC7Po00)8q9sm-61OI~q-Gc-FgakW*0uKQa41xpci38&R6MzB`fdkWl1KWWD4uk{C1Pl@l3lxL{;ei4tg9Idj02u-c6b*m{t%C#?fCJrt2h@WEB!B__fCUJI1TlaDfPn?zfdkQk0sMgj;(-NnfB>X~01E;Q2@!$=_y`LL0TBue4HFcG1P*}&2LuiP3JC#%0s4dh41fj%01}1-8H@xefCPzz1R#V2NrVI_js!IWrzs8=s{jIx1TuvH280ATg#<*000W2wJ^`pHiwR1A1TcaC1cCx6f&wRi0w#w9Ife&x01|`*LxBPxfCp-W2ZDeHdVvBTf(LSf0w9J2HGl(Xf(Mm>1O0*rje`UrfdTM<05*yQG=TysfCN&61U3K@f&^TG0xtjyg9oXB05X9DOo9S501JTy#DW4gf(O5Z0ycmIM1=x1fdnl87KH*ffdnl87KH*g026`)M}-18g9J#10y+c|1_T8bh5|bQ6a;_-euV-&gaj^z0zQBQON9hIh6GE40!D=dXM_StfCw0Z04s$8O@RcTgalTC1U~=;fdplR0#bqma{&bwgaTCp3=tEE1YCgxc!vaC01SWuPKgA101<)&dxZp7g8(jr01$x!bp;I!6cY;sh6GZB1e=Ehg#rr{5{Ljj0}Klj5{U%4fdzSs1d9QwE0Y9nga}B121|ehZh{0Vfdm+X1bTx6fP(~Lf&^}c1cm?yfeD#`3@iZ@6N3l+fdVRm01$x$XN3R|g$P`N1crbF#DfTQf&^az5fcf61Ym&#pNj-&f&d_a3FwRjo`42{jRbK36MzPRfd;Yx77l?3O@RW@g#>d35)lCn3lj{31ZMygfeGV)1onmmr2rCv0%L>-j06!03ltNB1a<%sfdX@Y3G#ykKL8DY255l-9fAZw01SZ&6aoqo4TA(`0tx{Qf&dzc1atrtg9K@U0*nF-6BL64Yk~yGfB+kZ1bK-BhX4zK0rQCjiG>7nfd-d^1cw3(3KD<@XM_Zch6J021it_giUgPesx80-lZ*tPn*aj=t1XTMmx2i4f&x*30#JbhPl5!Yf&`|82+#l$gb3t<0!V-amw*CDf(#jg0yu#Lmw^IFfe6fm01^NTgb4V71ebsUOoRlNfdWp11bF}xf&|Zl1cQbIje`Wyi3rbv0$6|qmxKh<f&{CB0$hLujfe!7h5}oG1eb&YTZ06oh5}oH1eb*ZT!RSFhXP%J1eb>bU4aCbhXP%K2)l&>UW5dfh5}%N2;+wWVu%EafdWW^42g#VWr7Ieh5}}T1e%8eXMzN{h5~2-5e9+`c!dIMg#??00&f5egao>S0&|K4jf4c90R{wx1df3KF@gzSiUhre1fPKlmVf|`fCSx+1ik^RFNqIMj0A{+1e}2ch=2ywf(*@s1eAdfXoCcTgb!ti1c-nQ+kpgV0TUF100@BsB#8hBfC27;4^e;s2Z9L(fB;*902lxffCRaM2{wQPiGu`~01|=(xPS_Pf&dVL2ET*}HiiVag$*=~1c-qPTz~|Mg9M0y2R;A+fC?Fc01bi%LI44P0=|O)8U+m#0SgQgg#@C31d4zHVS)fCfB+_d0!IJ~g9!@&4S^8d00DptZG!}e0}KlR3V{b>g9M3z5c7Zy5`+Y#0Sf_v4)g#FgaoC501g2P4S)qYganI$4KRcReE<u95hZ{Lh=c^E0SyX*1r-1jg9#D?3<?1Wg9gln1ayJ{-~bVX1nd9_f&veP4Ooi=sEh=XfB-E55v?(|1ci?P1EB<k0j@EI5R-}og@OW3fdWl|4P=7^kAx7Xf)Kp`5rqwDfdWN=1cibEMSuw$fdV~&1ciqH34sDff(a#o0!V@cg@OV}f&_(u0!xDpWPt)rg9Mp@0#AbknSlaPfCPnw2@-(~RE7<of&{^X4QPW6-i!o=gaTND1cinISb+%~h5}fE1cihGS%eL7h5}lG1e1pXT7d+Gh5}lH1cikHTZ9C5g#uiJ1fzrkU4;n`hXP)L1cinIUxNgNhXP=N1a^i3VS@l3hXP`Q1cinIWP}8jg92uU1Vx1cXoUoYg92=g1ciVJB!mQofC6}l2|@v{Gma4_kpyOg1Ym>&a)<<G01}1`Vu1(bgal581ZIi=5QYE<g9K)Q2@iq<c7p_Ffe(<000@Bs0sskw1ZIN>{(}v)fd&VO1eSygt%?M20ss*dg8~nN1ZIK<4S)mThXiJY02+Z11pp0z0p)@K4TBIH0Rat$1ZDsef(uoH1ZIK{QUMDAg9K&(41o&z1QG!Y3KN6`bb%9U0Ra?)04jq7S%d^igA*qK4FQ7){(=iK0s#yPg9L(s0+NCNW&jd{062gIXMg}=gal>;3knGl0e}TQg9N&P1X%zSfe74$02}}TfdbTq1ZIK@ONRu20kAdd1XKaBHHs0djRaAG1WbekTZ|O=f)T%h1VNDmQGy8<fB+GK011NxQGx<901JW$`h)~gf(a;q040O~3Wfw_fdr$31W|(#$$<hsg9JT-0ziNSQG*1Hf&^uP4e^2q)`$dKg#tr@1W|<oLxKcRh5|!^1Ve=aM1urFg#tx`01k%&MS&5vg#tx{1W|?pMuP-1hXO}}1W|<oNQ4pOg#t;02<3(XN`n!&h5}222*-s2OoRkcgaS>51W|_qPlE{7g#uBF1W^DHgal!U1aX1{K>@NioDq!x5}^b!gb|;F2$z`zF#r^R3igBukBkH{fDyNX4PS%=DS-r9f&>wR1R;S1tAqqWh5!(R00@BsDTD~wgak2w2>OTwF@Omoh6Fx>6b%3kg#;vl0Cj-~WrPGvhy*c#7l(in;{gE-gaikH01$x$GKK^(026@(GKd5*h6GIj3xO0$0tx{WhX4)$6Mz5@g9I@E41xkfgAH?m4y}R*4}t(3fe=oD3#<SEf&d(a1TupO2Z016f)xCP1TldUssXb(=L8u6v^kX#g8&kZ1QwAQ4uS}0n*<hu0vCY_E`b6Vfe2@Z1Qvn>a)JaFfCO@c1Pp=}7=r{Vf&w9h1Qq}jg9HqM0wsV9?1KOlfel2101Af)w}J!~fg5y(1Qvt>D1!tRg#svp1Qvz@DS`wRh5{;r4D5yiDuM`Sh5{;s1NesmD~SXag#<K)0xg3CG=~B%f&><Z0xyFE2ZsVMf(-130x^OJl!gK_gahV>0yKjJ7K8#eg#-oxwL7B`6@(0pgAAXK8D@wGCx;A$lmqsI2p0eog$$L301$=)_KE}EfdnUo2p@wHRf_}$02G1`J%t1)g9G-06XAse+<+TshXd(?6WE0V>46pQffM%t0fqz+fdCqY1NMRdD1-y{f)6x?1NMRg%Y^_Of(Q(O1KNlK_5u?M0fYz(hy(V34}F6G9Ebzj01}7;_JRaVi2xjc2wwrVJ>dh~0k=Jy5W<5DJ%S8Oj~T0n1J;EH^pFGAf&ur51J;29%!3E)fdlD`1J;EDxBv}<3`c?kxP%Adfd|-z5h8{I%!L3bfd}G&1QLS;9D^0<gaf>T9dLyJ4Tb^;f(Pt`0ttiz)`kKKf&<ou0t$iy)`S8Ig#*@x0t<r!)`tQNi38RE6NCfDh5`<Q1F44s4}u5mh5`_S06c~Q5rY5^h5{0U5V8TdKco;tf*DGL00xyAQHl%AmIJ=71GbI_w2KSn01}`Bwt)eYgafvN1$KoC(1rjSf*bFN1Ga$|kBS4fhXbgB1AT@79EAsvj|ZLr4T2l4jRUrY1K@=NwgI_8+XI>bx<Q-|(SZYQg8&7Q83C3HfR77_kOP#358Iprlz|6yg9DU`1Bw6=f(M9+3$mI6l!OC$02YD)=7s~5h5_e>3yuI2h6i|r0qBzhl!gK6h6{0p19kufj|W?W0ql|kl!6Cai35}YyF-o-QkesFg9km87+9JQQiua}iw{zT2SbDt*oG6xj0+)#3n_#Hg^dGsgb6f;4^n{&`h^cth6fRW8ndATb$}Z*fdP$+180>7D}n_+h6e$Q2OWe1g8{rn)dN`py+w)+)06{Kf(G`H7rmYi(}V+4lMd5>2Lpr(y@C$siVo9^3cZN~Q;q;002Gf3`Gx_+g$~n&2F!vXAd3T2g#&Jl15<_p#(@sgg#$#C2Iq$X$dLnLg#pTg2G{|<N1YB<kOMW97X^$CR-6i8hYEm<62FNOkAMbQlmjgQ5{3?Dh7MMR12usVSb_>hh6cBV3Pyq+Q-uH;0TKy>4pxN&CxZ%LiU!4p4psmYj0#|m2C4zSNzVfr0l-O?4bY7P6Ok56jSbM83HpE<3y2a501ANs3WEa^f(E9H5&D52&5I4tga&Yk3Gjs$UjP(_5+Z^Q41*E+g$dw;AMk_*W`iH~g$eqDANq;|1%?UwhXXH%4bT7+k_q~b24(@lOQQ`{iUReO6_kn%Ri6U&oCZn&5rqv!l@*+b0`-IuRfGcdf*hxX0`-9e--ZS^feVj@02+cEwT1%^fD_`30`-OsRe%?g011Nv^#Q_7$pYB{!%dqE&4>cikQB{^0@H;62&)3qg$Y%I01Ax|w}u_bg97J)1?H9%;fD<2gB1yb9w&qX(}Er>g$4724G)C^(}Ny1h78St0fLMI(}oPqf&qet488%xPqYkF01}r1wWJJG01=)7)uR+3hyt~Q5DI}3aE1b#f)<N~0-J;Zvxoo<j{>y;#ZkionE}R8sSC^i5|RRwqYKQG0+WUagNP4whzN~^0+Rp}f&$K#6JCuEbb=Gkg#vkl7wLorW`Y9|h60m=1?Yqe%z^@whXREG$5XHiRh1H$s|!`10(P7dpo<oEgbeqE0#A(sc8mgP0mxOo0$TyeRi+BgkrBzP3eEr#fd_z(1n7(cRgM*@h6N*$5#5juHG~Kik^)tW0!IPLSFj3Mlo1<+1h0h(NwW%B01~AFIff0UiUK)`1fl`US+@co0nAyZ3Dl4Tf`$Zcf(F663Df`*iv(_s0vUn=REz={hz$jd0vU<~VFArsunA(752TD1uf7RliVv)Z3384B{sRmR&Rwzr=K;@MrU>Ja1P_W8sKyB6j0RAH4)KQ-u!acPjRDvJ&|k0!c$E%1ivzix1F5qE>46}!0nuTu0kr|rVX6oPk^!}a1DD4L1%?H5f&sOH4U>fdwEz)>4OaovW4i~Vm;s@k15Bp{iUHJRssW7w)n%^-J(U5C%LhG(0fPb7XT}EOh5>oA2IGhWG6C0VrU7LE*lDx|iHH{5z6Obj0b2ptYySo|0twn}q5(Yt+imUz<c9~m0o-ra1(cTpS^?d0o&gmB-f`OnM27`C0pD}r1oZ*nb(#R~0pWGi1f>DucgPDng#gq6<9U_<$N}Vex(bnn0Kfs|d%^?00p@*@0Hp!veYFWx0qB3O9gT$rxdG{cjsS=O>Vc#i_=E@|0qcXR0;vJ)g^B=f0qupM0%HO0hnP30g8<3_?}>&0Q~~gbk~OD-0ImV?i<1V^0rHK406PKmjgAH~0rZc9FD`=sEd=$E4)&3N0H}jKaR~R54ippll@t>")

theorem good00 : goodE 0 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 0 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 0 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 0 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 0 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 0 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 0 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 0 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 0 rows 2 2 = true := by decide +kernel

theorem rows_good : good 0 rows := by
  intro eta' he part hp
  rcases (by omega : eta' = 0 ∨ eta' = 1 ∨ eta' = 2) with rfl | rfl | rfl <;>
    rcases (by omega : part = 0 ∨ part = 1 ∨ part = 2) with rfl | rfl | rfl
  · exact good00
  · exact good01
  · exact good02
  · exact good10
  · exact good11
  · exact good12
  · exact good20
  · exact good21
  · exact good22

#print axioms good00
#print axioms good01
#print axioms good02
#print axioms good10
#print axioms good11
#print axioms good12
#print axioms good20
#print axioms good21
#print axioms good22
#print axioms rows_good

end Uniform2752InteriorBandSieveBinsData0
