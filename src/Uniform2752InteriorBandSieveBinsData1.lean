import BinDifferences2752

/-! `bins(1)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 1`. -/

namespace Uniform2752InteriorBandSieveBinsData1
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 1 16633 "4x1Sc7!Di`of{4m77h~@f&c~s5*Q8=g8&L05f}~<5gZN?7zYU$2MHVp2`B&o7ytnr00EvI4j6<00stI@00s~!2N(w&2cI1j784W}6cZK_fdB-700$2i6cQ5_5fl>^5fc&?5fl=E00;pX5rF^;fB*^y76}a&2@DYug8&Ew3m6Ft5rY5=4+<Cw3kn<w3K$6%0R|QU1%v<x0|XcW1cU$!6$2On1Opra0~i4U7y$wt0Ro^O4ipoE0LOp;Y5@)sfdC1G00;pS5rF{EfdJS65)ps^8-W1Zf&dPH01bcug$E7?6bTj%2MK@xB8C7AfdL2u2MH1phyWdf01*HjfB+YP0TT%p2LKHL76$+U42S>=1q&Dl009e#01*HRfdCPJ0Lp*>7lHr_011Ks1%Ut$1PP%b4i=060st6~01ku!V*?fk76*a=1ppX@00#ve2cjVq6N3S601|)!Yk~o3g8&GD0O|t~6BH7G0eb)ug8&Ku5rF}PfdP$z011HrEeQz`6Acm;2@@0zfB}Gn01p5Rg8&c)5(^dy5)%x80gMC^6b%azg#aD^3xohK0SXp@0V@Iw3JZh)AOH%4055<6t_Tql3kntq5flx900sgR3<`k(;RFo<2@D2;02u`V3=IYa34;I;0Sg6#01prg1Qr1c3<U%U5egOo3k?PYh5#S{1cU%F3JL=j0SpNX1quTMg8(7{3Il@xGZP8}7y$|k1Oo{c0SXNU0~P@a3<ZGz4G9Si1_BlV2@C}SfdC$f01yZZ1Q-Dc3j_iRi2xRW01kx!76%*w2?_%Oqa%R=N`wFe01|`%1ppI+0!;uEf&xy102KfcfdWE-0&Ic+1p*Qj5rP0Ag8&wR02Kfff&x#00#}0o4gm)Vg8&c!5`hA3fB~C<0%(8&k%9mn0S5_%04;<9ii7|if&eRo0(^r2F@gXSf&#V)2^1Cw4ha(t5fXv|jR6b}g#ZzN0*ZqG6MzA;fdYU53=V(*J%IwD0Sya?03-qn3=x9>B>)P501|-$$N~}y3xohB01AQtH-iGc01AKrG=l&af&dl(3W5Ug0s#pYf&d$Y01Sl!+5ifK01%4;>I0-D4i=XH0+<5^fdch`00V{q2#x~?2o4wr4jcy#r6qs^3xWd<01|-%4}=7M02F}$2mld*0}z4)dV&OlfCP4e11Nz51c3p)hX51;2@MQ_0@wo-3=I~60eS-y4Gar~01*HSh5!<Q15W`75`h2-fdScp00{sJg#aZ03WfkCf&&DB11kUufdfl`0Ahjw5(5$u6bpd^7=Z(X0u2icg#aXi01^We3JeW_19t-x4HOK514MuUmw^Li1PTiV1r&h-{}U1o6bl6g6BYpt3keJo69xqY5ekO@7=Qo`hyWS@6oLawfCFrR16F_nkct3J0R#hw05$^(0}%v>08s%75rG3kfdDrE1AqgSfdT0P3lS2605Jv&2@wqx3Iu@zV}JnW1_==i69xnYga9pr19E`?3I+oO0t*om1c3u^0SpF%1AK@88iW8Cga8Tx3=0K;1BL(*fdDN53kHAy3y}aTga8(R1Reqd1OkTuDue((g9En;4GIPW0t^KU1g0m01^)mPg$4kF01ko$^Z*lv1FrxQf(8nM1_pu#7J&i@h5#4<5`qR1f(AbU2N8t>seuFOkN^+>34s7cg#*}?03e71>4E@U0tXTifB-mx1IK~`!hr$;g8(&w1IC2|&HxO71ET=|34jCAfB?IK1Dpm83<(kw3lWC^7Xb?qi2xV?6oLkQfdk!u0Mv#6Mu7%-hX67F3X1?U01ATx(g6$$f&=`300;sR2@-(-3xEY-fC8a|05}B!3lR(r6NCUNfdpQN04x9#f&>hL0CR!_EPwzYfCSlu1R4Mif&?3a0MUT}C4~Sv0|^Wh5rzOFfdSb85)p_5KZ5`i1QDkx4i>Zk0sset1Tv5S1Csz302qh>2?3}nhzCu91WJSmx`6@|f(J;01T%pG9fAZsf&dhP01t-%1%U)YfdT)30XBgLZGi+*01Jfx5daH=03v||OMwCsfdo{71NedjLWTe(01Afy6omjMf&dDD02P7&9)JOPfdn&$04Rb06o3M_g8&|Y22O(neuM%?fCr+10xy9Cm4O6F02YJ-NCFfE27&}VfCMps0CxZifdn#&02=`W7J~u?fCNqg3Izs%2X%k~G=KyGfdCDG1cHGC8h`}Vfdoy7067B+5d;H^03M0}IsgNQ09J(n4}b)1fdEB;0|t!%SAqg(fdt-x04o3!fCu4#1u}sE{(%560Rj|)1Q&n>69x<g1_J~F6N3N`0Sps@08Rk{5sLsG01=A-9sv{)f&__y1q%ZL3KJB91cL$!3=@C^>w^FwngBh906c{VLk$cH1_c8G5flpq6B4N_j0A#&1dN9WMgS3u1c-qF*N6ZZf&`j@2rPjHj)4R$fdqqv2ttqm5C9W^1BZbGOo9fRm;fLE5`Y3;g#>(w05E|8{Qwk!1iFC)<AVSQfeHkM1djj=gan2F6NLnDfdpiO1aOZ48UPD`1XzIuOoIeD0}K)k3xNjJg9LH_3xEQnfCmeU05*#N9Ekuo01Ao#Q2+{r1YZFS4uJymjsQ`C3v~byfCdJD1EYilZh-<P0t*uqh5$E#0N#WIlL8D05rqIJ0SgU)3Z{YpcL)m!0TBue4HFcH1h0Yws00oG3JC#%0vUt=3;_)kfCRCI1iOy}%mJz`y#%_C00xo(1C<2L0jn*H3=semg9#3T0#<?oe}M#g02YA)cY**4f&dhP2?2)*AAkhJg9zGy1jK>@VTK6nfds^Y2ETv<ih~I0fCyuT01^NSg8(Ir1g3!kQ;Yx<g#bH%2?~J%ftLU%fdYkt3}%M{G=K!eg#v_u1dfUT8UO@}02>bk76}0i3lt3z6ABUr1O*m{0yO{xjQ}_R1Bw70fC%M>0#kwn#fAclhy=HV1d9L^oB%wB0+50P^MnFkf(clF2)Kp>ngA4t1Z@BefB_bS1goL|Ab|y%01SZzCW8eC01<%zQKSGs0jw{C2{eZc<ck0bg9#{#2{ecVtN;>>2}}S7fePA!4CDY4fCv4E01$u%fr13efdTM_01%A;FoXagjsP%)350?K%76mEg9&Vc1tNd~pnw7;jRdj>6Ab|j5fT&&f&|Hh2?~t>8Ug?b6oCsPfCUPM1eO32fdW;E05t##iU1sf01f~RfCjdK1V@7e>Hraf1hfDOfCO)g033?|ID`qq0}%-e6o3Mbod7rh41o)801AKx-GTs`0}BcP4TAt2gancR3xNU801|@)pn?K?01Si#x&R7-1qy%wH--eTg92)c062sRih&0`fD6X~tueO*vyT7+tpu|Ht}%`Tu!Rl601<-?yMP9wh7H945`zhEf&{;U01AK*&4UfLfC4{(4T^#QE`kYkfdW8*2{D5J5`YA-hX4|Q0z-oYbb$aigAKrk02G1%Cxi)V01|@)*n|n3fC4Lt02F}&frJ1k0uu=mj0CWU06YQ#1_g%%$AAD0fer+K2J?Ufdx8Y8g#v?u31*7`9EbonfdsII0=k0)u!RC?galTH0y2>R9)kwpfdUwU4Yh{?iGT#`i~t^v06d2RH~<EM4TOaT`h)~go&X?#3-kaHg9L$r4lw`%gan|00-1pYEsg*{0k1QS5qXUSkb@Cpg9$=}1dxaXsDlYwgb{~=1c-nEvw;M702G4&2!R30mH-Hd05AX&ff0z103d+}AcGDJ01|=(pn(8qf(`tD1o4CpG=U41ga9Id1e%5b6o3SSgameg0s?>qpn?R0f(HNq0e}LZiU1ml05p&UkN^#V6IlQOfD=!G1U!HWj(`DWfedbt02~Gj0SOTl3Jik|MSucefduA&0z`@c9FYJx01AQy9RL%92>O5oV}Jx(fdr6`02}}efdFCw3Jrh_C4&TzfCE{92g{lOI03LV^8|DOu{DYkB#Z=Z026}^=YjwVg9L7j6+?j)SAh-UfeB854akBCJ%I#nhX4tI0v~`4>xcjnf&w9e1X_UtQ-TCWhX53V04IY90DulXg#=mv5`hGQiU1UW0$+jzs)7k_fD%QH04Rn8ZiWJ2fe9Xl0$_mzQi=c@00f5s9FPQVhXM|Q1a5@_V}t}>fdn4}3jqxZ6N3OAhXQ4S1dN6P5`hEqjsPBq0!#q}27mw_h5~7W1dM<MF#rjI4T%60f&>nT03U+{E`SFNfC9yU1WtkgdV&OAh6IiP1djk90kSua5)y|9-iQdsiUc;102qM>?t}yeh6GNE01%4=CIAwF2>*is7y$_pg#ZwZ05FXJAc6#5gal531b>167=Q*{f&@;35M6=<CxQeUfEC$-1Wtkmn}Gv$mjD`t4oHIpPKE?rhXhW74_1H#M1u%?f(;gc5zYV;gallH6ukfegb4bB1MPqV-kks(fdW>54PF5g0fYc5fCKx00Ac_UkpLWl0kZ%UfdRCG1Wtef-vkN`0TUF902~3cIqd{80kk=a5)PmQEQAs;f&dDG4Ox-|EP?_2iUcEq0sa6Bf(X8Z1Q><@6Nm&Nf)YN003Lz~0F3|?fd~r#34#O|fdV~&4PJ);6oUXLhXiPW5>$c+nuP*Bfdnjt078NUMgRng02=@Vgc6DX0fPiOf)b7Z4S)n7g9J#00ziZWEQSI>g9HwS0w#k9xP<~Igc2Tw0q}tc$BzIWhXN{s1T2LDM}-6|1q%uZ5djm11T2RFN`eTQfdC)?0f7Yogaix$wL6^=oQVwBiUbUa8S9D&TA~CD026}<GJq4Ag#-+T1T2LB5QP9Bg8(pv1PqG+AOI1C1Ok8-GKB;TfC!C-1M-3taDo}~ga8_d1SWw1b%6*dfdm<X6fOV_fdRgX02_n@#(@~5fdmbP1PlNZfdmbR1Mr3fD1jB<0~87Y6ORBKfDbN$0k?w;>VX1Zf(Et#0fYcJfdSM45)%P}033w@#e)dSfdR9E4e9~5J?8`P0k=Jp5j27Wsf7%Qgahh_42gysPJ<n7qyy@L0o;KRG=c%`fd|@#027G=>Vg5`fd~SI04Rt66oM9pf&dDF7Gi<};DQ>+jQ~7`0s?^%G=UlhfB+4G1L}$Z8UO@}02=@Vg8)>50f~VTG=>5mf&=P?0v>}5gogqji393|1PF%$A&~$ch5{pl1KWoJBmf108f1q8C4vY;hXNRa1KI(&Kcf(|iU-`38UTh2B#{g302Gb@5QPJ(g#+4}03d+{e}e<Uh5#^^1ImIEa)ASug#+P&3^9oS8ioVpfCGGk1ImIEgMtIRhyXQ*1ImFD&4vTYf(|T(1Lgn=gA&dF0f+<20uu@Wj{qEi6Qzp)8~_S}4jPF74uA)&0l7ip1FiwOL7WgQhZ(An8MKBAzJ&*xq64Uc0n3;Jr~nd!1B!+KD2M<Qf*w+V02G7=oPYp4g9E6I06c{O;DG~<gC2i`01b)&8UO@?02_t?4u%2zf&d(W6>oqVK7<3PgaQ181E_`p{euIjhXLY(1E_}q|B(P5h5`YA5QT&TnSulLf&e@LyF;80t&s;ul^F+w3m=sat&;<xh6iJf03e0~X@&=bt^<jR15}Lzi2wkCAM%C+iGc(Yq63M76Uu=HVTT7(01}4-iG=_TkpLWp1A76yMcV^y0lh_@4<!H-ga;Xs7+01G`J4*^f(qq_180H@1B(wOgacER180E;8I1#HjsuT{4<&{HzJUt)h5^2Z180Q;ON;;<gaQzP3q6hlXMzFShX)>m0o;ZINreI3fdglb16TpRN1_g>iwdHZ7oM#SsEP*Kg$kU801$)&X^RfnfdnCj03d`8xPt>pgdXFD4vvKib%h?^00El-8i64*ivvjl3=IH_13Qfd(uoS3jsrUZze&{tEdjtuiVh%@11EwCMUfWHxeg$N25^E2=8OOoiV7l!4j_X76o>|_iU1yw01Af=AcY23h6);o4j_gGa)<yng$^!;14D%a7?B2!jsqtF!AqVWL5~fqlol7P4W*S97mouGgb|sB29k{u8HE-90271*34{@Thz3Q00|}b|8iE~pg#!r!01^p_4W)!17mfx*0m4ns0__3AO`8oJhyv%45gV)x9e@~@gAGB46(55F=Yj@Ki~tmY9?O9O=Y$aviU1Uc04RhBr-ueWi~tk>0fh-@gaYS-9`l6-@`?Z(00e>_{eu7;fDIjp0_T7gGmHsl0mM(F45X9=-jNu{g&3fn45XU{@`VM`h!B2~6q<quwuB76gaXNe8*YUHuZ0^u00E8w8iE@`g#yWh8<K_)QUMYPg95t&#Zk!utpUbSn+zPJ0;h!l2&)38f)DA20(FKH!h{8mh8%*202HPZ)`J}2gaVC&9Iu1`4TBumg#xF89JYo6rvMXx0cC~)rvb-Pstcu*1!c1vQk(^IhXqrb6BvRD2!tDKgbSsC5p;$EaDoweg#vJd8B&M<4T1yN0mxOu0&fAyRiFzVkO%yU0%@!Z9*Y8Lj0+Tl8cl`{g^U0cmJ(Hs02G1}#f1V-gA&Sw1rUV=NP_}t0m@gf3aOJ3ldTG=#Sxo@3aJ1Rf(a0p0y6>2S-k=>0nAyZ3L}pY#jXk?01<%{3Y`R%027D`L5u(tmJr#E5bcTr9|6r<unDo01a^xAUY`U$ybvRa7gmY{M*+@Vw*mSA&t0YoFpvZ^h6Esj1M0g8FpLRAhX#{~1T>8XlZ6&n026}=FagkCuL#AJ2+@rpO}+@loesAH3=Pp?vH{2e(qX0uOpy)liWFea2uuJJf)tR04aR~H?S=>n0t(Y(sS}Tz2k?s?uAK+sumh|C)Mc&#nE};hrU!hM44{PrT)YQ-kq2ml0gnOJXRrq%l?)NB0~DPBwE@>@ssV8U*lDi@!Ic4Vwg$n82BQJlYsLm{h5=o+25te`ZKeT90o!e}1{R3|#H<DuhXxD*+;7$e#-9Rm0o`$;0U-h2aoYuShX*bJ-*e~%B>~`do&fp*;dRpl)dAvny99`u0rmmod71#!0pxkQ1UQ8N%mL+l!3tc47T^KqeU<>R0q1?S1E2xuf35>vivm>v>4A~}k^$<0q!7`B0F43bgRlbE0qlj20C)lIg`onE0q%#F0$qv)hym}3iU3{#@QIQoRe}J*0r88NBcK8i@{NW7MFI1TjsdL!^pAo8hKU9a0rioB04)Lbk%9otfdDB1_mhPI9|QT76cY")

theorem good00 : goodE 1 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 1 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 1 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 1 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 1 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 1 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 1 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 1 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 1 rows 2 2 = true := by decide +kernel

theorem rows_good : good 1 rows := by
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

end Uniform2752InteriorBandSieveBinsData1
