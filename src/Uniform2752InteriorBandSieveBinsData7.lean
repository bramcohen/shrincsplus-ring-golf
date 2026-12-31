import BinDifferences2752

/-! `bins(7)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 7`. -/

namespace Uniform2752InteriorBandSieveBinsData7
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 7 10992 "1FbO*7@`0I2^<cuGY%9M4igrF00saOivR}z5uE@C0S5`q015#B0j&TG0T>R6062;O695>403d<@6ala`oB<O62bcf@53w~A784W}6cZK_6cZK{5{Cc?01<%z4FePr6B3*N3IPcXg8&Qx2@H+^4gd?A01p5Pz5oyb0S1Kt5&;1PmH-q01gHQN00W2s7LWiHkpL=%04V|l3lfI_DTx3*00M#lDTDx60R;?$04W6mvNsMC6N3VufdZBQ5{du`f&z&G5)%=j01JcyX8;m`0wL}I4*~!U0fYb&0ssLFk^mI|3#kAW01B4?7nA@kg#d(v0B!&hmjEmQ2NZ(<DgYFN0384mfdDK6vpEhHwg3VE2e1GG1GG656N3YA0umMyivS1(5f%{>6cV5S3V;Gk1ql-r4Ga;501p5Rg#Zu$3xxm?01KD^5&#N@022TT$^aAs0SpF#1Cj#_4F&~(0H2Hi82|-}02%-UiU1n`1gHQU00WBv9RLH203Lw^xtRbS0uvDukpMgb3j`9K06YK!i~ueI0<}AV1Hgm;1OO6_00n^nYl8#HrvMCx1HkP75C9E>01<%$8HWSM01bcxP>BE-01Jo!82}5V02%-aiU1n`3Y!2NfCf;A033h=7>fWng8+vB5}E)wg8)W`04f2tJ?8`81GhaC6M+XwgagKb2T_Fp2mld*0(*l8Nt*x)fdkD96cY&%5)2I%2^10$6MzHEg#Zx%3zz^B01AZw695X=02Cep3I+uh6cYgq2@(wp1qKlc76A<l2@Dbw1_cBZ5ekX`8vq2S02}}ViU1t|1FQfZf&h*L6bl6g6RrR}0s^={g9n2E6om(bhXc)r2Zn(JQl<b50tXQZfdCGG0)XZK5C9E@01*KV41@p^f&%=702ToN0e}K9i2xY@3#0%V01Al!8vqKZ033k<QJDZZfB>`r5|IE@0l7ip1FHeLL4pT?i36d63ibmN5)=`F20j565`YJXjQ|P&5r6<EhX4wJ1EqljtO5}X4TS&@01Jfx5daH=01^QV4Tt~|011Hvpn(BXh5!=)3fBM>00Dsmr3Dfb0SycZfdi$B02%-UiU1n`1c(3}0R;w)02~bg4GIhi3lS3%1_cBI6pH{I00YPX9s&ZpLx}^2f(7`D2TuSIrT_+p0~dk`@PG$k;{XtW35A6K5{m<f01Jfx7XbhPfC3$q02%-bi~uwM3WoqS01bc#HPHYZ0lY=f3itsB4uk*(0|yShMU4vSg9jCW3L1n8<bVY<02GY?3V;JBhyV(K0abtivw{Z=fC<+D5)^;~XoUa~01JQvo`4F1fB?&n01^NSh5!=<3KkIw5)**{IK==I011H%Is+6E3lV?^4Tb<00|5#J28sY000fEv8vq2802~7W3kn2{05|{xivS$}1DpUJ2muKS3k(wy5e<O@N&^BEzDJ1$(Sikuh5!nN3TlA}kD~w#1P2rm5)**~N`eTIi2x9R0esQ`5P}H;ga8tN2>gTq6oUgwhX5CV12Uul8UPB402=@bi~t-02Mz#%0fqt$2@!w<beRAg0l!JK11^{YD}w_l0l-O*11N<K2Z9PZivS9P28)RR3IGv?3N?ZRdw>EB02G1-kb(gAfCDIl01|)$D2D(N01|)&8G-{8h5!=)3X%X60TB{|15mjD6oCeIg#Z_W2Au*45)ps|f`9_mfdeRo02_k_f|dXrfCDIp033q@3Wou?fCFI?0~QJi0SgQh4HOa)1_c8I0>Mj-4W5nz3W5e{r2`6q4Xc3#^Z^qTg8&GD4~W?S2!s#Wj{pjS0{w*m4T1(#qyQQK3W)$4gaY6Q2@w+v0TK%e6oLQ_0tyKffdNDV5fZ{p&jRiN!%d0}9g70!fdPq!01A;1`GgO<01SZ!K!FKfg%Ih75b}Wu!hs2ahX4|R08N1q=!p>WkpL8d25bNcfdc5Y02GA+=!Fp-ga#0S19^c5z<~njiU1n`1eyRGfC<BZ10#U~%z_2g0mM&^45f_))Pe%l01=@841@w&h62ip01%4;f&dbM1@*lE5QhS`g#Z$T0?LF4mV*EngbV|o02+t|oPh*Qfex7i3=_ps#|4}N2M)$jiVPs30;m8IjR?Jx0;qxkV2T2tf&lq|3Hyfvo`nDti2{m-3}V6n6odtXffZ$e4XuCzsEPm@00fEv8wdmz3=0Yg5djl`4`PA^RsqLT#|x^31y-Q~jDQ8@i~@{+3J<FQ5Qzm=g#Z$g0*rzSw~PXEfdX-X0WN|HVFCfjRlx#r0|yStRgw!Mf&wa*2mpl=L;w<l5>uoCYk~nm01Jo!BmfGA027M^2>=v=4!gJj6paFFf))z_4FQ7!Yli_u1qB2K1IkyT3a+6Me}o65hXm4#1lr925Q+z+g8&kX0!{%80fhoI011H*MFR=}%UQbuGy?|?%vqocDT5HhkPyv;0xpLHZNCC8f(@gA0rI;56o3if0SOU+19*Z80RjWfTcZiMpaf!u2JY|)xP$@yf(oAl3IWbtwE_JD2M*6&p9wgG1TT>fT$ToqoCcYV2{@4e6oMA9fec!m02GG-3V{yd0nlHs2+@@bo4E+lf*LEO01$%#(Sic0fENe>(P6Uz%>mM3p$J`;1_8SWU4k0mf&+Ac3oDHP6oC}&fdi6?02GD*@`4bX0n=lm2mXrzxs(lTtOx$81B3tohY^<n)Mc+0Oaawpn+KPO0i}=%7M%x|j|`!N2bYHomV*JMf&;RQ02G4~^n)3T0|W)uXQKx|pbQ#^366vS2)PF!004y#xB>y!X{!Ny0oZAq2IQmxdxZc9s{wn42MGWQg%L%A0{8*hYsUtYxe!YL0E7wf0}BD#ZKnZK0o!e$20)Soc!vsQtOh`W3YmogKLOltum$du3H_V}?vfEf0o`$<0Ve_8ai#^Dj|p<21)7HmE&<<jy9Gy)0#KF#0s-K4o+9A^;dQhG@QVT>g#rkG26}`BX941O#{{5`2e|>`d71##0pxk61WJ(yeun_X0p)w61OB86ivi|+mH@K>=Y6pQs)P)C0}Bf1f368vjR2hi>4A~}nE~p7rU<r&2FU^IgO~^{mjNIF?1hd1e*x`<oClDG1cCwXhnN`uivVZ=?}>^4WC8Grk{5=C1nvRxi<1^lg#b?h@{NW7O9AtZi4^IEC8GiKkAx2Gh#b}d^^t-AG6D9Hh9(pO5%-gY0A&IZ`IUhNkp")

theorem good00 : goodE 7 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 7 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 7 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 7 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 7 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 7 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 7 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 7 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 7 rows 2 2 = true := by decide +kernel

theorem rows_good : good 7 rows := by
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

end Uniform2752InteriorBandSieveBinsData7
