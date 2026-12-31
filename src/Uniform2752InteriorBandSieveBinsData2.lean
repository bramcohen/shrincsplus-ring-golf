import BinDifferences2752

/-! `bins(2)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 2`. -/

namespace Uniform2752InteriorBandSieveBinsData2
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 2 15999 "1D+iY7=!=<2^<cf9}W~24igrF00saOivR}z5rqH<0T>R201Scv3kC-X7zYU$4uk**2nPuq2MHVi0T_q?1AqVz1EC=f7?J=21RM?=2N;9^0udYsq9GI(6BHH{6BZH_6BZN_hX4ow5rF^=0~8Sx5`zE=ga8SJ01|@$5djGefdCT$2@Hb(41fR$0Sgg>02P7&6aWi`02BZUga8T!3K$6s3K4?<4T1m+1{MJZ76Anbg8&Bt1PKa+011Tv5dZ^*00{vY0fqn#f&dHx0vG{+00V>o2M7Wj0Rp2V4ipoE0ZM@ZK>!kp011KtOac-U5sLr|hyWD;5rF|*fdP1d0bYRsAc6n~0S6R;00jUEg8&+W01^Zd69)+rhyWRf01Scwr+@$*01<}(5`_Q}2?qcT0Tu@U0SpO;01E>P4ha#601k-&8UPB401W^bfB-p)0274(5`h32f&c}G01E*L9Dx7@1EeJm7N`IM02qY;1_B2b2ax~;02qY;2L&7lr6m*-g90xC5*8AR00;#U77-H^5{Cc^fdWK@01AKsTZaG?fdVKE6BG>$5fT;@2@w+w5)6X?5DO9u5f&5?5)%mx3=4$-A^;1803!ekh5#f03Wfj^01Aiz6axto6AXg@2murgkN_lr01|-#tpW@R3x)t91`PoT3<eStfdD-P0SpZW1qp)y5(5hb5fX#|5(Ntc2@w<ug#Z@<1Q8R502qb<6^H;W0SW_#02hD&42J*~0~P@b41ogM1_Kcm0SgTVk^m@z00;#M3k3=T1cm@500M#lIfMWT0tpQUfdB>z3<UxT3j_le0SXNUf&dr?3Je7U2?7fQjQ}Ev05X99g#Z|W03ZMif&h^LrYC^|Due(801}P>1%Uysg99^+01N;Tg9A?h6p#QIfdd<X0pWxLHG~6ig99@F6oLaZjQ}8m01$u!FNFXQfdfy11C{~@2^5V09sm)918ju=9Rvps2@?&316TtL4ha;401<!#Rf7N&f&*Ou6oddLfCDRv02hz|761y102crXh5#4<7J&n4fB<2G022WL4U7OPg#al43V;9;fdkzF5(*2204M+ng8(~&00@Er1po?w1M!0Z9)bWBfC0IQ033t>42J{K1E(nt7PJ5Yfdj^q00V>o8j1tq02qe=2nHMn4yY*<6M+T{gagWf1{8$=2mld*1IL2~41oX&hXxh^6p8>8f&;*U18oBo3=I~60j~fPfCJEl01*HSm;e$03WWd@01BP}6aW!{1JnQtfdn3b03V<LD1ZT`fdl{q3JV4W6oCV31`-Vv3k3!ffdl*s4GRej5)%dm1Q7~|02_b<?EnOo02}}WjQ}_R1Bd_}0SW_v03VA09*O`Ri2xh{3K4+-IsgiR1bzSmfCN>512BmIsQ?6u0675>1d9MU00M^qIf4WrfdCBx0|f$r2W)}_3;_%VfB+1D1ipa)MSuYn1_==i69xnYg#b2#1T>KVHiHB%hyWUj02qk?BmxnsD}x7d02GA>a)$&_hX-_l1@Vah41oYJmH-$62N4N@07rlaV}S$+0udAmg8)s401$!%1Aqs^p#Ts734s7=g#>q%03ZMjg9JQ)1{;9`*#Q6vfCN#20FQzL(gF<(34sP6hyWRY2-B1R8UPE605kv!hyWV^3XK39i2xgn05*dJA%O&`fCFuY0GogWOPByPhyXN#1c?9&fCmYH1xtbe3<C=d2^53?aR&hl5ey9z3KE0>FN^>#f&`NQ4S@hef&{vN03d+{m4XD3g8)^407(W66AKX%sx7w!nSunIgao3n00V;rrU9!hf(V0&1fPNmw}1qR01<--bN~{72#JgU3V{l-01}4)3V{TpfdU7B0TO}$5P}GEfdsn%5r71vg8&kM011NtBZ35@fCl7(1ZRc-695XF02F}+%m5Ut04RU}zz7oz4GRGZ1_c&`0(<}zfCPz%04@LlfCQ$A02_b=qk{qBfCRw;3Izs?033k>`G5#ifCrv|1WW)FivT$Q1FQfZ2MY`d5)lm)3V{Uvm;gKh3K5L}JOBcV06hW&0uze>v;YHw1icFj5)Bj#1qK5I0uvF906>cXAOR5*g8&c$3=<8403QJn6pa8tivS=46cMa1hXkmE2*QjA^Z*g500sdE5`hGnf(V&}2?c=!xP<@^g#aL^01yEa5r6^vgb3RJ6O;fTfD0di09t_r76A<mgaoMo6M+PGg$XeN6955#0+xyZ8iND@fCO8C0|tr!8iNS2fC~lz2@`+^M!NtUfC+U44GR<z3KO*eIEnzLg9&qh2NHq>0RR$?062jSIe-j701AKu=!6891`H7i5(^U)h5$H%1J{cLvjMF!x&*U^1i7;WzX7f>jSVw{30r^%?t~34fdngz01AN#Scm`$fCR9E2<w0Zu!I5+gb4hA1h9Yv=79|40SgR|01^NSg8&nP1h9bx=79h>k^mHg2{i%>3=N+EC;<}<gAGWA0p5TFu!aCX00Dpmhl&6i00e;z2!aOpf&@H_033$_+yDfP05|{xivS$}1DpUJhXNSA06YK!h6F$W6oLd%g9K0j41fkLgalEH06zc%jQ}8>06+n+Gl>Z}f(a3Z01Ac;Re=j}qW}y52Z0YXf)K2L2EPCji2x9R0vNCW5C9W^1mT7NK#c%kg8(3b0+ECOGJp%-g#Z+S4P$}{VT1^_g9MNO6MzWofD4?802+q`ssIv!0vd_{8vqK5033n<4gd{-1QY=Y5r74{)c_m-5rPDf01AKvN|^v~gbEh}5eW+vfC);O05}1#HMazGj{pOw1atwhHID>tg%Ov64aSQA3WEt5hX4wN5rF^}f&uM-0p)=K*@6ikfdTA+2%m!h5`YA5hX4`)5`YH@f&?;#022TTk^mF|5fXz0mXZJzg#dD#04RY81cwBLfdCDF2wQ*#%YXylfdo>B02_b=Zk7NXfCO%b033q^ZifN$fe4if77PIk2@whs4HOfR03HJi2>}s+25o=``+yBqtN<PW3V;iWfdm}`5)lRkfC%u603QGXi~t~p1dad^g9J~G03ZRfH;oa^iv&)E5sRe+PJst^fe6k46BL602!RT;#sCO}0APa+j(`FBga8<T1Wtzl3WW`-01bfzL4*J)f(YJ$01bf>Q~(Ku02%-Qfe85o0Sprj3yJ_V01Ao#HG>1}fD{e`3;_}ggAJE}3rm0%GyoBR0}hV>9DoaeffMxs3=*vX90Cdn6o3JkfC#jm033h<u!07T0SgL?05}1&Iqd{80kk=a5$%fvEP(<uhX4wT72$^!*Mbd7f&wdm2%3Ze!2k<}011H&lz|OXhyW6T0l|R;EQSCR01A-+6oCl#011Hv7?J=Kff8qd1VESoD24<qh5{sl2%3Qgr~m<g07HQU5Q+dB00f!<9ESnWf&?su0zrfX9f1SB1PcKT3KN3>9)|)ag9J)}01p8Q4S)&8fCMa#03Lt{dH@Q63qu1G69fi;03L?|D}o60fCTRV34jlEfD(6t1MG+ZAA<;bfDRLY0#AViE`kWU0ku1h5t57uT7(gRp#Tho1Du8g42l2{iv!dE5`hSNtpE^%07wA|5sd&Kg9uOn6oLQ>g#aXi2wH^zIe`a)f&>481M`FkbN~Q?4_$-+8i5Z=f(VX+1Pp=?&w&6ng9CDc3^D=}3ju=zoPY|QfCMan5b*#LgajIZ6f^-60fY!5g8{pM2Rohs9Dx<<fB<L!0fYc5fCJTl0Ac_UkpLWk0keSww*w3lwms(q@Bz0yiV-xS1L^=0jSPvB1L}eSsEPyOf&rs|4t9qF;DrDai37}r5q6UR6oCha011EqGNb?~g9sLd0s?^p>WTmw00fEv8vq1^5p)0nf&<)*033w^9)ttxh5{dh1I&d21cV4QhXMtI04)X!2@(+s4FQ1&LyrI+hXM$K1L}nWC4>X&ff3$;1fGNg$^p1P#}KrI2iBeg%7X`Bj04Jm5T2j_5P}mtg#ZwT1ImN|B83bt026})%7h2WhX4%#0Du5>g9FNi05O6Gq<{=!ffD+J1ImI2@qqx4fdCtV1B8MQ+W-`S1Iva3$^a9A1Ivg5u7(5V01JTyuL24I6ORBKfDn6v0hfad(18L!f)73b0fhh#00Dv)Z~?hN;RCJ#x<Qf<EP?}PmJ7p$8Iu4KgBhZv1E_)lfq)P3hXa&`027M`hyWCV6%3L96oVBrfCT-b04RkAl7SfLfCaaM1E_`p`hf?Mg#a6b1B`+J{el65j{qEo0sMmtzJ~$*i36yG1IC8||B(P5h5`YD1DS^b^nwd;0lPz@53Y$A=9K^pgbQGY2TY3xRKoxef*)dq3o4BVRE7hJg9BrN3r2wf;)e@Ugd0%+0f`H3h69R&05kv!hyXQ*1B!tXr-lQHf(=N91Ev5AgA>~T0f+;N0uu@Wi2xji01kl(R)7US0lY=q18xDmMW7ERgBVVb7+8b@Xom*mzXNE36Xt;fK#~9yf+0774|JjcD1-xOgB^r{0kMG-p@jk1f&*xZ02_$|XpaCKgaO)x189Z;+k*pWhXLGz189c<-GT=Jfen6w1DApT9s#~bqYkN{2GfQLoz@PigaYw~14)q%sfq&?iUSnA14)MiJAwl&h671~1jdI0NrD3{fCi}nze&{tEdjtupAI2}2APo-&z1@|oC-jV4k3{M6oMdXfddnb02GP?Czt>zg##yrAa#NQ(}5tcfe2xP23Lvz8vq2D03413CxQXFhX$U27a4>D7=a1w0l`bJ4W^Y5va=1Qhz2T~01$)*T8#i8hz3Z30ltF`u!IS<h7G2H9Lt6crhy61g$8+#02+b`+=Lw-oC5m+!cETt?E%A0p$#6E35B^09)tz7f&#075iX4Y6oDSXfda{!02GG}JdywuhYcQt0_TbV8UO@_05XCFw}=27h7BHu0_TGSgM|g~0mM(D9a)P4$&?h6tPG{S1?rCl(u4xZ004j(-GLa?hy}%g0?CB{Bme-802+t@G>!tT0mV_r7zG0d4#rWN3>}C9r;rcXoeUk16Q+a=9fuQ}g94|51<s5B6oDMMfe4qK02GBB&65BW00D&vsDuKigB<IH1#*f28vq212#Nv6Q=<!}pc49q4={xmuC5D)r4K-r4={xSi-Ic+g#wF(86N-vi2xde2nv7`B7zHV0mxOu1sws&RhtVRqylP%00^rBYK03#jR*pk02HPYSA#5GgaS~58gPXG4FD5>0YiiWY6AoX%2&q<s;wDQoCNrn0!^F|eE<M~5F3U9O@#w}0|5%lS-k=?0nAyT3MG;ULx&KwtO_NI0xgjkP=Nv&k^mH;5ZsCcwSxqG0nJ;m3AB?C9<2$qybu<O2J4Ce`~l8gw*mVB&t0YoGmj5dt_d>$5rGyAn*<`M8d(4ohz7`n25SM(U%Lp)kpuIE0g%}U%K!j|0L1~(VY30s0n%Z#2v&;&zk&may9ic{2x^Z7;)EbE026}<LIKlb$OrR`1%}24^M?&30n}x#18xD;Wu^y*kqoSg5}wQlhlU~;0t(h=x(6+o9CV-q3Y`Ej0oQ4&0dWD?X{H9tmJ4=;0}Q?f%Yhe(0oiM?26vST@2djDj{!{q+HIx*Nden!uLd8L0ZF6=ABP430o-r91<aQeX`ljf0o`$;0U-h2akvF`p#dR>1zG{$bI1iKog@(f;B}q=`vKu~$^_Pi237&$ce(_Ln*itm<9V6@)B)sq!UQ=23*~#e6dQ~JwE^aRmH@H==Y6me^o0c30qB3W5&4A!I05N_k^q+h>Vc~R7y;{pqZ^)zA1(pxg^mDt0qupGDK~=yfdTG^ml(r}AC>{{iHZPT0q}{J23P^{i;gu$h#%zv@{NW7MFI1TiXp^;0FeRokAwjKhyXJI^^t-AF9G(EhBGGt_mhP=>;d_efEY0")

theorem good00 : goodE 2 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 2 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 2 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 2 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 2 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 2 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 2 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 2 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 2 rows 2 2 = true := by decide +kernel

theorem rows_good : good 2 rows := by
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

end Uniform2752InteriorBandSieveBinsData2
