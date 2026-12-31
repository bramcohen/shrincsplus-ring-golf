import BinDifferences2752

/-! `bins(10)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 10`. -/

namespace Uniform2752InteriorBandSieveBinsData10
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 10 8072 "1GYU57^naO2e>~D6c!E>7J>i<01}G;2LKVB00;pG3C#cs0RREM01N;Wga8czxj~!(2>=I=00R%YK@=7f6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01CbU5CH)Og#Z!(0R@%-6aWOM02KfOod6bw00{vF41oX`0s^~3fB}Dl0#AVgMgS6u011KuIRX+B5uN}Gg#pBY01bcu2krn50ssvGga8r(009h=02KfWsQ?xL3ZDQMhX6T&02u?kMGh9W00IC9o&W;_y+srgg97FP5*8AR00;#U77-H^5}*JI2nh`q2@@0z3=xF@4*(2>01yBRg#Zx%3zz^B01Acx695Xz02BfN3<iM%2m=fa1_gispNs$*00oKw8UO@}02=@Vr~n)Q1B(D100W5t9*+PI0s_8AfddqT00aOMkN^b%5fXy~9j5>chXWMt01yBTg8&hO0;+}p6@UX0i2xV?3y1(201Kr68UPB402=@biU1sp01g4aN!0@$1HefX6M+T(gaZYE1_p!x2!I5)fB*!81^$}=3V{O*3=|Uy5fTgy76}v*5fgv|3xxm?01KD^5&#N?022TT*8mhA0SX2M78DZ!3<(kq3k3!d3Kjtk3keJo69xqY6cGxF02=@VrvMxP1Bw7000WHx9s&ZvOM?a%02GA=7>5H5g$5de01E&SrT`2A2N4N^01g2M3FZJ001brz5djShga8wQ0_}wW76AYOfC1Kt02u%aqyQQK3W)$401Au%909^j&jRZK!%cz)0Eq(Of(Yvb6A}~=7J>nW01|)(28{p;01<!yCx-wEfdb`$0_*}23=M?<5C98>01*HSg8&i%3=N0?5&#K-2_1m|?S=po01DRt6aWE%0_6n~69Ekj34sFTivSt`1d0F~00f8t903IejQ|`F0SyWa2@4Su5(WhX0~7+pPm2P_fCn{<1<wExrT_+r0%rmT6bXO@)Z+jUfd{IE01}G=$N&q402cuO0e}I+lmHq43yc6X01AfyH3ba|3<||j#|XCr2M)$jjR>fN1(kpY*@OtAfCLTz6pa81fC6ZU01ANs?|=ZIf(4BP6A=j#6o3M#g#Zx%3xERNfCxc=0J)C<5&#N@022iY77+;&6M+CY#Q+q52&V-T3=|Rz5r74ah5#1>0SW~MiU1k_1d0F~fC7vM2?`4g6A}>(fdY&J0u;wniv?4F37Lif3Wf+Qfd;pu01N~N6cG{=fdY(z2D*s=5P<<C(f|;G2P%XB5`YIJga8zS0*r?M7k~nEivSu92Mz!Y0SgKY2@w(#6v$P<0&xQe4#`!I0&9f}34#axivS9P1rCV-3IGv?2l#>mSbzbj02G1+6M_K7fC6iS01|)#Yli?501|)$_JRUeh5!=)3X%X60TB{|0+YD_6oCZ!g#Z_W1t1U#2>}ZX6Acs+5e5YV1Om!ejS8iX0#AYj@TCGzfeNO91bYD!6oUW=febX+00@K(g^vIVfdWE<0yP2(2^4_<^8*nQ%UQbuH3J6@%vp*GCyN3vfdM9m01A{1LI4qg2Qq;K%7F(cg$*)?4LgAcjDZJBhX4|R08N1nF^LU3kpL8d1oi+4fdVhF02F`%C<X}=3lS0x6oLX30nJ;E3Ac>|WP$=901=@841@uth5{9e01%4-%>WXC1cki-5QhQ*f&u;t3<?Pp6AJ+m63$(<0saFA4$obR2|A$x_y7`(2A7fn_<{ifiUIF}0K|X?Z-)Wyg#Z(Y0osNMe5U{uhXD!&1O)~I&|k+0(}e^0p#kH72NsM0<A4XAr2r6t0nvd8=z<5W0s+xsvjNQk(qWPaUxERQmIe8R4gdfWgANa*0nLH{?f?sj03-kkh5!?b1G@kef(tj302F`$`V0vX6cYgo5(EYX1Jh%o2mqlCQ-lSvhXa(01Dvh^5RL(<011H%Mgs}~)Mc*$r2*Atpa+?Q47QLAz=Q#%hXY2x0i}WpR)YbNfCozf2@!w-nSu;D0t41(qX$Bu14@PkEwcwgj{$*#2`mE&0oQ4(0eu13X`cq?gaa&*3ze1x@0<kqhz8Sz1hawxXo3*F0|W!vYp({Dl?bb@29}8dS%(0Z0orY+50(MjZJ`E4mIQ{e21J7e{)G<Y0o-q*1@nsmK$HptsRi=@0EZ0g0o`$<0W1ODahnCBhyg5+2ZW#nqlFF>g92Lt-*ck{RG<j(hX)Oi1zZ3CgbXJG3jyGDp8*8{;dPq@1Ec{3f&d7H45Wk<3<2VIqXf0B2mb&7gaLX33jyPKn*iPc<awY3WS0XJhX*tP<$J*d7l;Zs0p@*{8HNGpeXs+>hXy(U=zp#Qf{g|l0qKE~0GR>mfusX5gaDL+0FMFdgP0IYmjNOH?1hd1e*x`<n-52b0CfTGhnNm=ivVc>?}>^4WdZPskqv!;3Als{DFN||lL88b08jz)jfMbB0rQQD3(<oC6o3nM0rZcA0iuckIRW*Nf&euE_K|`Du!aV`0r!)D04;?8Bmw!AgbsH")

theorem good00 : goodE 10 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 10 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 10 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 10 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 10 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 10 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 10 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 10 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 10 rows 2 2 = true := by decide +kernel

theorem rows_good : good 10 rows := by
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

end Uniform2752InteriorBandSieveBinsData10
