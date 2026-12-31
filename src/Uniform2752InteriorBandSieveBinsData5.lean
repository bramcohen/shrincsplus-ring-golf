import BinDifferences2752

/-! `bins(5)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 5`. -/

namespace Uniform2752InteriorBandSieveBinsData5
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 5 13069 "1E(nt7?uD62^<coD-IME4igrF00saOivR}z5uE@C0S5`W015#Z4u=3jfB*>r00Dpi5rY5-g8&VK01Sr!1%&_zhyVivsx1x}ng9X-2aNy&f&c}C00IxIEff|L6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01Bl55Q+dVhX5V{0S18p5d#wz0R@2o5&;Vmg#Z!&5`+K}0TKj+040I|A_4>p5rzOFga9)F1PcR<03nG05QG38fB*~y1PKcR3K56^8Uh0f0)_w@hX4!$0|E(x05A&%1q1^L3IePz4ipoE0$70pPXH2%011KuLIM&K5upGJgaT#&5`h9D+5iuW01kozkpT?>g#wxZ3=)9=B831H01|`%6$A?w4hIy2022rY2@?PT3=t9wfB-0k04D(v6M_IHfC0UZ04R_E6a^9s5egOufdC~12LJ&K4het&5RL#ii~u8x05bv$3JHY(Kno243=0kk5els_4i>fm0sse}00V#k0ssz(01Jlz1p}@z6cd93TLKam5{m!`1rZhz6BH7l01AKty9Ego6b%d!g#Zr#421v?01Jfx5daIA01^NSh5!=)3a<bZfdmDR04N3#5(y0f3<iM%S_2FX1_gispN0S}g8&%-1&RO~1_TNg6bTU%g8&)<1QLe;9105r5)ld(6cG{=34{P0hyXZ%0387e1B(DT00W8uI+_3;1_}ca77YOjf&g-W0K|m=I|K^^2@({5034S9I)DH<00M>pI)DJ`0ty2HivT+S0*C-ufB+AM03HGg0||)$3<ePt0uvIiGl2vDga8Bp5{>``fdNW`1PG@942J{%-vAJS1>A!Kc7X%U01bu&5P$>-g#<YO4S)m{g#amn18{)@@CXzK2@Mhe0SgR*1Kj`<f&eiA5etR@NPqwug8(#v05gIF8HxZk01Al!Hkbe$2MY=j76%Rq6N3OYg9HPC1Tp{=fCMv^05*mIHG%*%01}4)HH-jHfdD6i05E_6QHKBvfd>o$ur;>?Orrn;g9JqY4vGK_1qTkXH53zp2c?7rH-QJOg#ZWu5rG4hg9oLX01ANwJ`5BS2@w(u4HgL$5)l)C1U-cS5daIA01^NSg#Z%(3dH~v1PK!n5)_I66dVBx1_c%r69Ehf5)BIl1`!Gt0SyZY3=$It1q2j;01kox83z;#1qKrl3IwMB8~_7~0384W(*PcT1U3K@jQ}110*nAX00NBwAd3J$iU1&j1Ze@XH-iX002GA?K8FNIhX_D{1)`<^3;_obf(PS(19{#65P<-=fdCKy4TS&^01bfzC<GG+5eX831VM!W76AYOfC6xY04#$9L4g41hyWS|2N4tr6B2>|8j1ik01Al!8vzOnfe1f<0O7p=90CUp0D%VEfdMfA3JZV$4uJp{1ql)p3lS8h05|~(5s3ge1QZGpvpMYqF9EbUf(Ukr1SNtC)&mm~6cK_4(g79{fCzkz015yRfB+|l01ANwDS-qq0uc-ig#Zu$3xxm?01JZv5&;YihyW6T1sZ_?mxcfn01DRt6o3m}fdChQ0i1yZDT@Fa0R$F>0epc3L;wVc02~4Z1_X!zH-iKz01AKrLx2XofeWty6pH{k00ZU#9smN203QGXjQ}74wL6If34#ZZj0j8s5vBkJh6AaA2b_Tgh2sDafeN^V01|@)3Wfvmga8+S2r+>ITLKOT5`hC}i~t${3yc6X01AfyH2@8O2d#wwHpl=Rg#-)%6AXd~P=f>v2MZAi6ATIx6qx{U0k%D~1MZsx;fVkSh6ob@w>^yvV1o!7fD4g?3|oK%$p93M01AKus)zszfdQF-0Kb9=69E$ufD0dh1L}nU5daH-1R#J5sDJ?1j{p(?3Wfj^0tyxpfCTJ;064_}6ovtKfCv+Y02c!R3Izs=02%-UiU1n`1d{+90|5&P1dRYV00WBv9RLH#03L?|C4vAR2muKS3k(wy5e<P55d#7gxIc*p(}D*ih5!nN3+I6e(W3wi00)5$Jb?qsf(g`#01$xzxY7U+f(k^001|)-K7;@ig9FNk02hD*vZMeS01Ao#8vqK3033t|kbwch0t^WefCTil033w_%7GAE02GV>Q~|j`v;(e~3%id10|B~0j{~TM5B`D+z>5G1g9nX?015yRh6}rb1wQ~2fCRRJ2a<vTI)DSHg8&kM1E_}p5&#l_1>J%Jl!gEk01A=-6af(ug9FgH02F}-c!dBLg9o1i2@(;21uuXD8G!?+g#a6a2ZWXY9DoC;hX5Rd15Sql#ef6h3j-Dm0SgHc3K9(z6OjNO3=0VX5ef_q6cZ8#1O<)&9uNu%0SgQh4HOa)1_c8I0=q+v51Wnyih>7er2~qA52%3#^Z^qTg8&GD5xdy{2!s+0j{pjS1AT=64T1+$qyQQK3W)$4gadql5hei)0e}x`f&)Z?4Wt1H5r6`)kN_M93jqlc6bcLykpLV53JDZ}0ek}y61+v*18xDmMT!q2ivwtZ0nLX13Xv0Vgc92T41otgfePS-6JUoEX@LtwfeQnN01|-!O@R|%i4$p&02F}-Yyb&?18B7X6omt5g%hZR2M~b+`GE+qfdgoY02=@VngAS!0iuEfXoUgWgacWD12+T<0SyWhg8&|f0o{TFXn+fWfCJxw15APj)d9Xojt-}c2GoNN4FD0L01Siz+J*y4iU1Ic0|EdNfd=)x01$@*HiZBZg#${23TlG@7laOvqyQQK3WNX~hz?eO6;Oc=NB{wY0}=@g4G9qx5&;Ve6NCd;fE6DB5&?q-oPh;Ffe{k}3=_Xe)dMa8z)6Y@BB28)01}M~J(2?`f&rw810R9`J%9_phXWpk027G=3Wg43zyK754kCgO5P=V$fCDIs02%-UiU1pn0~(D09EAb6gaass0l9+%3Wou#fC=ma1OmZJ#|@~322`N~3V;V6i~|aQ3(2bh5Qzp<g#Z$g0}6x<wUPiDf(9as0}6@&8-fDhfe}%F5I}_h4uKi41`z=h5){Hs&jRiN!%dP6Ac6v?mI-}@6-NLPgB4b!0_cJPga8YO03-kkh5!?b1_l5Wf)P5n02GY^=z<x40Sy6=0_chW8vq2E033h<*?|Fwfe{{o2|NMBPofN`p%i+A2_1(8%Zmlm%>WRJ2_1s~5{m-KfC@u`02hS`DwO~l0Sf_&05paIt%3?s0s+NQ#|$?E2M)$jpbQ^_6T6TT#e@Q<hXrH50;hry8G!<8wEz^40;hu)@qqzLfEVYB0*i+L8-fqHfB=hv2#SIX5ds6pQ=<#0paoQh2wwFIsEq=PgaUq&0&#>08G;P_0}27iRlx#q0|yStRi6tXgasRs5=E8=`J4y>jSC@>02G26pn(p<wg4273n736*@Xc_fd{ey%2%%ntd$M+xeBa;A6T>i5QPzd026@$XoCVyga=@V3Qd3lGy%(5y8<)=2M)|xp$aFK2Tr*PCxjqRf&@r`4RwtG6oDAIfdpoo02G7@9gF}xfC<Ke16P9-Hv$9ATcQcJivkps5F)Gzw#fuyh6!AP0NDY~UAG!`0nc5V2{woU_mB)Soe4IN4?TnlHir)~g8}z~1Z9i>6oD4TfdTiO02G53xPu;50|W)oU!w@mpbnyk3z&oe2&@R7stcF^0EH7A0|5%rVY30u0n%Zc2wS89%!L35s{zb~2!M?R`;`C`g%p^D7t#UKW5);ltrMiF1G)eJh6Zv0)Mc*$qXE@rpa+za1#5>4rK|^(ivgpN62FN9gM=A;0oG@*2RxGuEv*MUjRB670e%73X{!Nx0oZA#2H=kijE@H3o(Tnj2H=ka9f=EW0oiN228)*h@ty+FkrrJ6+HIyOI04&jv<5Vb0>y#?kE8}PhXhIi+;7MQ;F|;pj|sK`-EpD;ApzcTrUi+X31FHH<bw#{fe>#2-*dVJH<%TXkQmbe;B}q=`vKu~rUc=Z2xN!?9ESv-0pfSN1d^Ho_yOa2ngG=S<awq9Jdp=&hX)%0<$Jpde~b>>0p@*{0J8z-eXt4Gh6$qq=zp#WMU4-40qKE~0GI*lfszQMngKTf>w}mZzn1|X0qlj20Db}Og_{~Qh5&Q{?uVETJc|Hl0q=>50Am60iIEp?g9RM{@r#%N{{j*6jfMb40rQQDE=+<2K>_rSf)l8U05bvgk%9m(0rruC055_7WC8b+g#jr75&4yYD}?")

theorem good00 : goodE 5 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 5 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 5 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 5 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 5 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 5 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 5 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 5 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 5 rows 2 2 = true := by decide +kernel

theorem rows_good : good 5 rows := by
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

end Uniform2752InteriorBandSieveBinsData5
