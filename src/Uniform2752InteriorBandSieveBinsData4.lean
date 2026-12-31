import BinDifferences2752

/-! `bins(4)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 4`. -/

namespace Uniform2752InteriorBandSieveBinsData4
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 4 14124 "1EeJm7?1!02^<clCk_-A4igrF00saOivR}z5uE@C0S5`2015#Z4u=3Fh5!!$7=Zv7fB+W)009_>00o5r2#x>)1{?qZrzs8?ng9X-2ZR6vf&c}G00I#l2dF6&784W}6cZK_6cZK{5{Cc?01<%z4FePr6B3*N3IPcXg8&Qx2@H+^4gd?301txz4gd;+06PH|6o~*2g8&@?3lf9?9f$xcfB+c=3lS0u76Ar<04M?$0R@5pDT4qIf&dNx1b_e^i2x6R033h-3k3uT3j+!fhyWP?1BU<^h5!oz0||xz2>}WMg#Zfy0tt`+3IZ4b27&+)1gR?y6cd928G!;201}D-34#Ix0umDup#Ten0w(|xfdT=o01t}*4uJp_g91qa5{&>H0S6R;00jaG6A^&`8i4{_1q}ff4iOW90#gAD5`h38fdCSM03v_@5dsks3ylC11QH7o76*X<BMAop0Spca5(^OujQ}=)027J;BZ>eJ0t*TWhyV=%4hf6^9G3tM02qJ(CxQS81F9_!7PbHa00)f#1AqVm01k)%3zYx`1{enpt1T20g99T15*8AR00;#U77-H^5}*JIfdak+6BG>$5rqH`01Sly5C98>01*HSm;e$03V{QWf&dc$3W)#|fC0^d02G}7C<F-+6AcoE06c;Ly9g8!5)%mx0SpF#10@3t4F&~(02_t?Er9?S0ul=ahX5J_3j`7ohX5M`3k3ucjQ|`14FL&)02zP)r-T4e2MYuV5)=vp5sLsf00W2sIDh~hh5$GL6A^#_9E$)shyYZ801kx!RRRhF355U|fdD}O5{Lj80udAfi2xe`69R|;9EkuL0s;{dlmHru05XaI3<43XFM$K?ga8Bp5{>``fdPwy1NNr?42J{luK*B%1$l!6GyoKb1Ns0Gj{qQn0)d1B{(t~@g#a)B4T1n6fdmAA1N?#jC4c}F01|)%34;JBf&do*5etX_82}5002+h@2?7oY6N3O4f&>+T1Q7rffdW^G05bpzg8(#x1HOa+G=TsZfCZ(905t##i2zQ304Ib4?tlPMhX67F5{dvA01=e{8L9vn011ZxA%O$Q0j)8*1Y3~=VE_(@1Y!UVk^lpR1Ze}VF%%Pl2ZDqIOo0cAg#ZWu5rG5dg9n0}01ANwQw$Un2@w(u4HgL$5)l)C1X6_n5daIA01^NSg#Z%(3W)#|fd(i56o3E}q5vqK02B=Y3I+uh0SpNe4HOFn27&}43k?ei3=$It1q2ik3W@+500gH18~_7{03Cq??~MQ+iU2zR1E&ByfB+o;6o~*HfCQY303HAWi~v0V0*e4300N5uKLP?15vTwl02F})paHKlg9uvy6om*}hXi<s2ws5(6Q%$R0S6I+2rhsF^{xOAfdGh&03d(>9{>`K03d+?r-J|x0S6I*1aANhg#aM|4Ge_<69E7Xf&^rO19AZX0e}LKi2xY@3#0%VfCyy)4gi4$ynz7S0SXI%01klw7X}Fu6AKX(3W)$W01B4?H~|U~iU2qP3KWL`90Ljq6A_jG903s%ngBSY08|7N3K6h1^8|1Ku{DAS&4~nOf(!Kl6B2+0Sb_pl01|)*(~STM01<!yCx-wEfdp%T1ablq3=M?<5C98>01*HSg8&i%3=N0?5&#K-2CjhwLxuno01B`G6oCRYpa3WU0e}Q+g#l**1qKm|02%-UiU1n`1c(3}0R;w)02~DY4GIhi3xEemfeY>c6pH{I00ZU#9smN203QGXtpFeavNwqYOM(b8j0nB}5vBkJg#;Ud2vLCyOV0oh0S6L+1U!oXAb|@nga9Id0!M-XB!viAga8+S2%~@kdz1hg01J!&Gyn>R05t*)3k-z>P5~1Pf(XKc1KtM<5eX9v3KA5x065VA909XA(g>oM1TO)!IgJeYg9x913@U^S^neCl02GY?3V;LbhyV(K0lR<!ZGs4w0TU5`3=)6@EQJ6O01JQwVt@=?fB}V%01^NSh5!=+3KkK71vG&GIK==Ih5@#K2$zNc7Xtwb1qO-$8UO@}02=@VlK>n80SgKQi~u-*1RaM034j0{00WEw9*Y1w00Wl*Jgxv900N5uAAt<c2MG!b3=<L&4T1n40u;47i3nGM2iS%H3Wf}ufeLk_01N;JfeuB15L<!@c!>ZIfdSak01$!-=!5_gfC}P;02G1*42J+0fCKcT02%-aiU1pi1Jr>JBmfkG1R8+>;sOi_5r73YiU2r_033<{IK%)P0k%EH1Mr>*76G?Cj|1w35ZQtZhKm3Sg9s6c015yRh75s%1)~5HfCV;!2o{0?Tz~`Wg8&kM1L}tW5&#l_20?-Y)`kER01A=-6af(ug9H+}02F};7KH#8g9sx62@(;21zUgvJ%I!2g#a6a2ndz{9DoDrhX5Rd1I&j41AquY3j-Dm0SgHc3K9(z6OjNO3=0VX5ef_q6cZ8#1O==B9uNu%0SgQh4HOa)1_c8I0=Peo5RZ!k%7qW@r31==5S)Prh5-{4g8&GD32fN_2!s;_j{pjS1HFX+4T1;OqyQQK3W)$4gae>}5_tm*0TK&?3&Mg9hye)^fCA2t02~Jk0SOTl3Jemh02~4e2^4_=m;(_Kxk2Frt^vA1iV!J_1E_%k?}q>ikra!C6f%Ja!hs8<g%o>-6oi2c2!RX7hX4|R08N7wdWIC201A-+6oCis011HusI>qTg#)OC02hP@l7R#{feCPd1E`7s8vq2F033$_sDcBig#rD91DSyXSp*9K4GI&303L?{<AVdnfdCHy3Jrh=zJLR$jsPBj1VDfUJ%Iy^f(LW~yF-o-tBeO!gAYLf5upGKgaaCe1B!|O5Q_ss01|-*b-e%(hXZzn01}1+ih~Crga8+V53QsC8UPA}02_!8u7DPafe$bM0fPfJ2@DMh5fl;u3knm21DJpopaBvAga-hF0eyfBtB(L2fd#vP5>o>V6TC&+18xDmMT!q5p#x|D5{(M~k^^Xh0mh00UxEQ&fDEID173vy6Nv*#h7V}K02G7|CW8-Afe{&i189l>8UO@}02_+~T8#i4g#p@x189Z;+k*p2g#o~X2QG&J-GTrufdGhs1K@-MN&&t{#}2B62GpSgN`MEwi~~x545_OC5QzrVg#Z$g14@Jd4UzyFf(D|C14@bj8-xQO011E(B7p--h673f6M+LuhyyN!17?B&=Ykg80l!Jr11<r;Ns<mCf&%B33O$7u%>WXE7Tlx*D1rf|01Jo!BmfGA027M_h5!_T5`MS<6paHYf*TqE4FQk?D2f0Z00f!<9EJh7g9<o@0l9?(D1Zi@0s#{eg98cy!AqhIsG$}AgbCh<226_vRLuYoiV5C>01}G>3V;hDf&dqV3G0;r8UYIdiU2eK3Wxw3hXV?M1#Ex=7=;4vf(tGJ0m4ns6<PtqO`r`RgB3uK6-tBx=!XU5zXIrj5nO=+thE3Xj{@j}8T5exZGaIMivrAw02=@VngASz0f>SjB>}`wqYS5@1=EHJ9rX;SjRMJp0=$I+uc81NhXtvE4m1M_0mV_sAkqR3#!;UPAA|*&krTz12)CRFz>N$akpL8e9HfB|0k!}XlMEk$1mb}J4UY^1fCXfQ0cL>(WC6!huM4P^4>Gw6sDdHMv;Yu=68r!YfdPbr0*izQ9EAWE004m$%8CFQivn-~$W_4ta03Sp$yK2XA(jXTxeFnLBISYv!GR91jQ|vZ8n=N2-<tpwhYJ^u02GA_A%g%Hgc25n3d?{ZnSun_0m@gR3apC)PLvUttO~5p1lf)PPKF9;026@+UjfTmy8<)=2M)|xn+hk00xpmZW1R{oj}Wee3MYpUqk{r2f&|!%02F~3xq$*Mn*bDq2XT!6JcI!xgbCFF&0C`hwxAFShYY}k00^uJhP({G004y)^aBA3&Rw?&P65wdn+Z0g0r!Of2&)12g$Y}Y2AP!r6p;@yf&^iJ4$*@KVFLsO&|k+0&#e`9oCFq{0pb7vg#xnz0nuTz0m}i>VW0?Fk_GjL4e6{1T8jb8krac00k@d|6om*F0n=l!2m6x^XRQbOsspJ20EPgz0n}x$0iyxcWu^y{j|{kv2a}!&^neGGj{|Oz7AA}Vj{(+ay9Ya$14W(#C7~FT0oQ4(0e1n|X|x91ivt>h0_3>{+<*$|g9e}h*=wT)hp85kq!2xi3fTeLZKf@>0o!e+1}>2bXNnJ8qy{dA9H;^c+;6%C+L#x{pc_a5-EpD;ApzcTrUitS30jZ>YK#SPf(@hr-*dYKGO7U&0pN9>0Q&*qb*}{6m;n2S2pj?8cg6&bj{_|M<9V6@)dA#rx&%6h3gQ9fd%6mFjR3y^=6#j`vjOLQunE$J2ipPYf1?9sm=XK|>4A~}m;vg6k^>u>0XG5bgP0HzmjNCD?1hd1egW-;n;I^L1e^ixhomQr0q=>50AT^}iH`y*g&~0f@r#WXEQtV50rHK807U`wjfyhIf&ym&^pB1pM*<P`k%9m(0rruB0aJq)r~&trg#aT05&4yY2kH")

theorem good00 : goodE 4 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 4 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 4 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 4 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 4 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 4 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 4 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 4 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 4 rows 2 2 = true := by decide +kernel

theorem rows_good : good 4 rows := by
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

end Uniform2752InteriorBandSieveBinsData4
