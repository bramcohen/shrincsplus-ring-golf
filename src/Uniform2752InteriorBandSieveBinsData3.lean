import BinDifferences2752

/-! `bins(3)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 3`. -/

namespace Uniform2752InteriorBandSieveBinsData3
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 3 15099 "1EC=f7>WP_2^<ciBMuZ64igrF00saOivR}z5uE@C0|yBh4uJp$g8&eQ01p5dfdCkR00@Hs0|5X5fB*)700oW!0|p!b0i-1k7?}V91P2%n2N;L|0udYsr6m*=6BHH{6BZH_6BZN_hX4ow5rF^=0~8Sx5}W`E0SOI)01N>M42A#=0TvX301W^Of&dPK02%-bg#a6a02&Gk76}a&2@DGn5(<I<C4vAXhyWIa03Z(v76Aqp0R;&Q3K13o1_=#;01N>P1cU$<0R#z!03ZSc0||xz35Ng^jsP420vG{+00o2q4}<^?3m5?c7y$zUrY8;*6N3S{fdQ}p5{du`f&rrf5)%=j01JWv$AJJ1g8|5k01klw6@vlV01}M=903OufdB;p2@?^402+b-5&;ntfB+|m02zk>41oY|3<m%W0Tu@U0Spca5)py`CV&7Df&eLi02BZVivS>r01pBS3JHh+4Fe7d5ekX`9G3tM02qJ(B8mVZg8&nR02+b-1qBKTrzs8=wEzMG2NnkofB@rw00V*m3zYx`02qY;2L&7ls3{Z^g95z*5*8AR00;#U77-H^5}*JIfdX;`6BG>$5fXs{^?(2m01Sly5D5zw6cZ5=2@MPjh5!<R03(V35(f$v6bTU%4HAF?tAhYYfB|iQ02Bfd5)**{CjbhX04S3H6b20e2@D1j6M+B=2LTKX1_cQc6ovpR1py2O5(@=|02u=l6bl4}05Jj!1q6Tqt%Lv?0Sg3x05ymJ8h`-Uh5#A@3Ihp-02l)b0}&F402l!g6o~*D027q}GLrxphyX|s0u})a3<U%U3IhTW76A(l27&+;hyZo~0)qgjg8(ZB3<(Pb3IhTJf&eOq06&BPNf8MR1_BlV3JnGW2?7iS3k0bvfdi<700aOMjsOLL0kVSwv8MnG0S5_(1Gj+$(SrlA02GG<vH%i~03d+^KZ66dfdh?*05F0BwT%EEf&dVN1I>d2y#o#j6Agm{#eoCC02GD*BLNK(fCJKl04IR}8vqN004sn4XMh5chX5}C3xxnffdCnT07roXqksTOhX5}D5(<d`7yuEK02!tL7=r{Jfdlb?1X6<l6afJZi~uWz04jk5V+RfZ0SpNe3JZe(DTV+%g8&GE07(H23W5ZH0je#t1TljIEQ16phX4$g00V>o9f|}`fCNhet1T20fd>7A1TBFF1%&_z01<%%0D}hon*a)d1T+T}6A2L#3=I~60n7jsg9IT35fT&(4GV?<5`zFEi2xD+3WWeA01DRt6axVY1_glwWD^n%6bl6g5fcg)0SyZY3=$It1q6TuBZmMRfCM7|1d9M1i2yf>02~7m3Ih~}0387e1Aqj2mH-}s1WB9#JgER400N2t9smM~03HMi5d#7gfCMXn1vCW%3j_%Q6MzEtfC7zx0Th4&hkyVfivT?W0ucm^06mBRJca-a2?+uV5flUy609$S2p<3xg$N*r1c8SLB7p`#rT`292N8k@AAkqs01<%zSc?D<1r!qp5eX8F03d+?cY^>B0|yZl34;KAi2x9R2pfO~)0O}b01brz5djShfdilb34jEAfdG$!1FQlK3<-e-bO02E04#z8euV%qfdC%>3yA<T01Jr#Gyw_}hX5M`3JVhvmH-?95fhpKIHmwpi2yf@05*mMSbzYygaq_}19X4{d6)n-hX6E%06zi_3kiV=_yMgkxdfVo2+xKDnyml>0j@EE2;GSUmVyhP026=*+kyzI0TvQ~2;+?a3IGv+04Ik43V{Tgfdruf5eyB501yBRg#Zx%3xfa>0Spa@01|=#_kswxfdTk|022TThX53Y04D$ni~uOK02BZLfCQR^0(bxvfCOZV02%-UiU1n`1c(3}0R;w)033h@N`MGOfCrj^1LXh|ivS$}1Lgo800N8v9{>W603Zzu3<(ku4HOCm1_T2F6P5r#gaq7;0AK;HGl>L*f(WFH2><{QrT_+o1cZVJqk#-{p8ya62NHn<b)5hpoB$Aj2ML7$5{3kY0TT>>2+@HArGW;tfDFEX0-J&WE`<pMga9#t2<(agG=l^Rfe3~M5eX9v3KA5I0381S90&mn5)BI!5egHh0E_{!HM0bChXiYh1azkadI7ODjSWkK2@rq>MT8ATfCcve6pa81fCL(d01ANwZh!%*f(Zx#6A^$6gMb8Xg#Zx%3xEWqfej1+3k;6{5&#N@022ZV77>614}kzU#Q+qB0ib{h2!ja~0}Bid0e}O7iU1k_1cm@I00Dsmos0k+hXK|A1dRYV00WBv9RLI703HAWi~t{j4J!f)3k-n=-GT_~02G}7AOW&Bi3rky2!n<I3Wg0IfeQws01N;Jfe!P55XXWG35fs@fdTl?01$)^V}k$^galXs6M+OZf&?^%02hG={Dc55g8&+Z0HcBc8ifPGfe*F;6bgy}H2?~V033n<4gw7U3xEb`fB@)+1N#2}90C-xIl}}prwFV8v^kFiEQJwmf(<!~01AT$m52Zeg#o*S0f+z=fdRLI2%3Tcet-llg8&kM1T2RD5&#l_2Bm@o7={2701A=-6af(ug9KE$02F};nuP!tg9xX92e*I)qksc{fdnjt0Js4P3xNoXivS#m05^aHEQbIbg9I#x0zrWY0tyxk0SgHc3K9(z6OjNO3=0VX5ef_q6cZ8#1O==B9t#Qy0SgQh4HOa)1_gi(CyW3e00NBwAOW>IjS*Fg1Pp}`<D~=)f)hA_1CRg|g8&GD3H;mu2!Rv1j{pjS1OJ5p4T1<-gaDp~02+V~zyJw@2y}`7Gyn>U05yXHa)1+o0}KHY3xf>Pf)85(2@!w-?vMZ+2MYlS5flmx60HCn0tyKffB~3*2`-rc909gH=L7How>^px9*YC&fdUbS01A;6VTBbzfe1!{3~GTDae@^;h5!kH49<ZJjfVgdf&fi|6+DIj695X402F};asUZ|1M0N^6omuoh5#3X2o`|`L;wMR02_e^`ho~C1OW^a4GVz?7K;EJg#b5%2r`EO%7O#xg#sUh1KWWEd;|*t4GI&303L?|1%m_#fdCHy3Jrh>LVyG6jsPBj2j&0@feJ|j6cYpnfB+tc0wsb7aDW7$fCQa^1MGqb76G_Fju5Df2iAiSZU7OX01Si!T80D4iU1Ic1A+h&fd}`!01$@*wuJx^h6Boj2iAlD7lROxg8+sB2@#I~8j1ik01AZwu7ME6g9FNd7m<MwF8~3919k}v4G9qx5&;Ve6NCfUfEUmK5&?t<W`hBnfCkx~033l7+kg*I00Dvk4uJ+YfdV`O3=_FQ;RCJ#x<QH%ETIFa01}N0!;%B2f&n^;1D}EcXMhcfhXbC4027G=iiQwwzyK745G;cbLxBOsfdi<42Sor0fB<xY5G;xS8;b*)jQ|{l0sMpmsD=Ukg9D0%0pf%Qu!jNTg8(fC3kebt3Jn2)2fvR19)SR+fdoE;1BwB=L&p!Ug$Goj1B!qF7>omofDMbQ01$}>RD}Q%k^_o|01bi?8;SrLf(Igt1B!|O8-oKxfe{e^6oCVah69QK6M+MZhy!kh1Ev5Afdx+j3IP+3033n>A%Yb80lY=q18xDmMUoFDf&(X(3jc)|LI4tj7*V7HXo3OAfDWvO15}0p6N?8102G1~#JB(yjss|c3AX_a0fGZ)gA_i53lsnZg#a6j189)|9EJhfg9`eG0o#cKXoUlYh5_A%1BQSHJOTj|5`zOu0lr6~4yvISe1r;~hX%}x2Gq>}5Q++(g8&kX14;o50fPp|gbH_r14@Sg8iWY=0sspEiU2eK3WxwThXYE11<Hm4N`ee#g#%`S1i1hcfCD{+11^FL3jzVZN!0@`0l-P14kCjV#*h}!gaast24uejD1s88fdcHc02Ge{D1#f~fdP+z5?g~H8HEEVhX5Oj3M!ER9E1V5g###t0l9+%D2D;8feKau!AqkJr=SK?h6&yE4X2F*355-(hXU_`7x9||355-(kOK*b0{emiQ3DDA!cETt?E%A0pA8>`1{skRNtOwBoC$!94IhyJ6oMX^fdY}X02GrAAAuYGf&dMM0?UOJHHQEkj}0Gy1>%JPh=Bsw0mM(Q45pP3aJCGlg#~Q101$-~d;k-H0ic5d$%F{nh6Tle0UCk@-;e+riUP@w0<8hXQOOtv0mf0G3?7yU#k&k1f(06a1wMff?2P~vfgHMl1zei|6o(8HjsO&e3?7957lIriiU1k_1d0F~00e{!<bVinf(29o$5WyUr;7rMloJ!I3#ZQoRFMLU004p*+KvKoh6{dz2qpo@Rlyo|0|yStRhtVShyrSm4xF6}AdeC!gbN^t5*&j9YJvq(i~tmY8n%G~YMlTSg&N9^02GA+YKj^w02YG*M1=>y0m@gS3ag+Ie}@hAga8Pv3VXf{^@Rl4004p+JcR;Ig%;og0Se1my$4YN%vqZXCZqx`g#ZYv0xpFLON|Ffl>ii_5VnE@=ztJag9jx81O?4o#|gEq7hIeKfvf@(004yp5CQ?tUAF=I0nc5a2{e)hl7|mNtO+!W0rim<U4a4NjsO&#4=;rX>H*MSun5hQ4!5lc&AJYs004#n#sSe`vjNKi(qX0uSdR_*t_WBF5rGr$n*+d^7(9#tw*k{*y9fA}1DBoycd;7V0n}x$0iOZYWwZy4ivwzc12nq_jgAMQffc`l2W0`)XQKx)sTi@e5#5gr3jx<@sxZz0*lDH)(2)y#iV*I&2GE8dPy!0sYq|z}m>LeS9nb;VZKeT90o!e+1|*gWTZIC;s0Jj15y1i6Z@UH1ngKPP0Yw4baiRes0p4+@1$veVPMQPThY215-*d(VDW3vF0pN9>0Q&*qb+`o9m;n0%3gUOz1d0LUd71##0pxkQ1UiNY^8w|1qXY4z6dVEOeU<>S0q1?N1EYostpVtNt`Y%_0Gt8ofsz220qTL05bT)+Z~^Osuq#*r?1hd1djai*p#qu#?uVBc&WZqT0q=>50A2y`iIF9Bg8*Iu@r#%>6#^0RjfMb40rQQHA<zO5^pAu9k%#~@0rioB051Xdk%9$<f&gRz_mhP+bpiR6fEmg")

theorem good00 : goodE 3 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 3 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 3 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 3 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 3 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 3 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 3 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 3 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 3 rows 2 2 = true := by decide +kernel

theorem rows_good : good 3 rows := by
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

end Uniform2752InteriorBandSieveBinsData3
