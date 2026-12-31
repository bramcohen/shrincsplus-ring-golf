import BinDifferences2752

/-! `bins(12)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 12`. -/

namespace Uniform2752InteriorBandSieveBinsData12
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 12 6410 "1H45J7^DCK2fjxR6c!E>7J>i<01}G;2LKVB00;pG3C#cs0RRD}01N;Wga8czze$_`?EnXf00R%eNfZ_n6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01CbU5CH)Og#Z!(0R@%-6aWOB02PJ+2?zxY1PcQS0>Mjw0ZoGf1%Uzl01}D-34#Id0umDuo&XDl0g{0L4S)a#?f?%001W|z01^TK0SuA=6#xsK02YV<HwFv~3c^he7PbHa00)u)0|UcN6cd92fC3U05{m!`1rZhz6BH7l015~R4HgL#6b%d!g#Zr#421v?01Jfx5daIA01^NSh5!=)3d#T!0s#yLfdZlf3=IYafB>J202u%UiU1k_1d0F~00fEv9E|`D0|NrYPk{oTga8Bp5|97|0TB{|0;s0|42J@r?Enw}4TAs?g92lQ02P1&hlv0f01Jo!82}5502+z_4FU?qQON?J1IAGl6M+R9gaU_w1tNq12!I3sfB*!81sa<G3V{NS3=|Uy5fTgy76}v*5fgv{jfDUa01KD^5&#N?022TT*8mhA0SX2M78DZ!3<(kq3k3!d3Kjtk3keJo69xqY6cGxF02=@VivS!00|LiWg9Rl36omyQhXRm=1t@|53jh(O01N^L5eb3-4gm)V<^T`?4TS&^0Syd<026`&aD@OC0RRDj0i1~d82}5402%@c$W_AvZvn|wf&~VN0%d{+iv$xA6cHAJ0Ym^2fCUVV015yRfB+|l01ANuX@LT80uc-ig#Zu$3xxm?01JZv5&;YihyW4*34sT_fdUzZ022TT*8mg%0f7Q(1rieh4Gal|0%;Bk3<(Pn6A}gm1OpTT%2$g5O@Iaij0D&K5vBkJhym>a2NVf_1l{8R5P=4Gg#Z$Z0!{!6g#Z_T0yP8+3<}Fxy9Y!A2M)|xjR!S@1fYNhW`qYYfCEzi6pa81fC2A_01ANsu7CiQf&`cZ6A=j#6o3LRg#Zx%3xEP;fCkQh0IiPz5&#N@022iY77+;&6M+CY#Q+ot0SO8V3=<L&4S@m`0|FGyTZ;r@fCun~01Ac%zJUddqW}y92NV$!6M+I1f(4I>01$xy?$Q7dg9ZN%2Mz!Y0SgKY2@w(#6wY0>0saFA4$obW0r-UpBZ3B%ivS9P1R{w53IGv?29SaRq<{fy02G1*CxQU7fC2b}01|)!_=f-z01|)$LV^M0h5!=)3X%X60TB{|0wA3L6c7pt0SgQh4HOa)1_c8I0?=QL2+WQF<bnhar2*uD2+e^5nE?|Ng8&GD3Lwq^2!a990tyKffdI+_5fag1vjNTl(qW1SUW)<FfdKP|01A`}`v4Jv1?7PQ_JIZ4g$nD33iN>nKY<1QhX4|R08N1k>WK>UkpL8d1R?+lfdS5m02B!f3IPcd3lS0x6oLV|0n=lS2mp-(o`M0z01=@841@t%h5@>Y01%4-f&dbM1HYXB5Q+h+3JeMf6cY;p5fap8uK}h3)n$qYo1p=w01}M_agqV1f&kcx0iA*Xx&jLg42J=ng#Z(Y0f>SJ%Yy-ufd!8X2@w<%0TKiT1q0S+#|K1(152R+k$?rrjRBF211ky)3keYu5&;Sn*J-N(eF4~Mk_PF50X&uj_Js?T01|@>q@)3Tf&j(<3y1(D01Acx6MzEyfD0E35fT&%0TTrV1OwS?q6V0u3i^Zuw1)!nivs$N01%G>S%C@<0}27!ZKnZM0o!e$21bJlcaRE!gaK8D0;Zw?RfhnofeG*d+;5`=^`HW(js!cK1+{?(gn<MM0t(%6qX8`e-f^D=rGx^Ej0t~-02!MFrGNmGfdnan4UGc?1K)G61y+>@5SalRfdYF72>=WY3jqq?b)O8a0pWF_1qPJ^n2rGlhXlk00R;vG;&-A1xr+ewhzJ~&2m}BCg$h~%0pod_0N(-Rd7A`ihydS_1^I;wL4yIr0p)w61RtCS8G!)7gbAqw3jyYRmjJy1=Y5+4(2@YXg9;3U5Cj3}f1?ACm;-(T4GigllK`Iq>VcpGLWc<Af)1tv3hRTS0|$)+1Oe=YjufE*?S-5Nz=sJG0q%#G0*H$MX#wwviU4H+@QIEEQ-%^Lf&kC~@r#oT%Y^_?0rHK8089b%jfxc#h6Ppv3iOYJ3oD8MIsx^Of&exF_K|`FsD}tU0r!)D0L_H}B?0-Bg#bn")

theorem good00 : goodE 12 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 12 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 12 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 12 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 12 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 12 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 12 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 12 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 12 rows 2 2 = true := by decide +kernel

theorem rows_good : good 12 rows := by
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

end Uniform2752InteriorBandSieveBinsData12
