import BinDifferences2752

/-! `bins(9)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 9`. -/

namespace Uniform2752InteriorBandSieveBinsData9
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 9 8994 "1G6~}7^(mQ2ems66c!E>7J>i<01}G;2LKVB00;pG3C#cs0RREY01N;Wga8czwmqBy7XSy600R%VJroub6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01CbU5CH)Og#Z!(0R@%-6aWOM02KfOvj7%`00{vF41oX`0s^={fB~3;0(5}_YXB08011KuUIG#m5uN}Gg#q1x01bcu2krn50ssvGga8r(009h=02KfWsQ?xL3bp_jhX7E402u?hK@JwS00IC9qyPg0x<M2Zg98}?5*8AR00;#U77-H^5}*JI2nh`q2@@0z3=xF@4*(2>01yBRg#Zx%3zz^B01Acx695Xz02BfN3<iM%I|B?21_gispNs$*00oKw8UO@}02=@Vr~n)Q1B(D100XB09*+PI0s^~3fdfy300aOMkN^b%5fXy~Sf>CChXYUT01yBTg8&hO0?vj26@UXxi2xV?3y1(201Kr68UPB402=@brT`p_04f2zMcV^j1HDBQ6M+VCgabu^26==42!I6?fB*!8263AJ3V{Pm3=|Uy5fTgy76}v*5fgv|ON9Ut01KD^5&#N?022TT*8mhA0SX2M78DZ!3<(kq3k3!d3Kjtk3keJo69xqY6cGxF02=@VrvMxP1Bw7000XN49s&ZsM}r2E02GA=lZOLMg$9*^01E&SrT`2A2N4N^01g2M3FZJ001brz5djShga8wQ11*IB76AYOfC2Q002u%aqyQQK3W)$401Bu8909*c)dMR5z)6AzfQbVkf(f1k6A}~=7J>n&01|)(hK&FU01<!yCx-wEfdeIh11tg&3=M?<5C98>01*HSg8&i%3=N0?5&#K-3DAK6^M(Ku01DRt6aWE%10@9#69Ekj34sG8ivSt`1d0F~00f8t903IejQ|`C0SyWa2@4Su5(WhX0~Ct@9RLH203HGY!Apw+2Y?6Dj0R5t5vBkJhyteq2NVf_22|q!5P=9tg#Z$Z0|)>Mg#Z@;00Dpj;gkRx01J!&Gyn>R05t#&fCe?002~3rP0a~+0|ySnO^pd?g9a6V2$_TlV}Jy302GY?3V;HrhyV(K0TF-zr-B9z1QQVn5)^;}=!F0g01JQv9)Jk}fB?Ub01^NSh5!=<3KkIw5)**{IK==IfC*;>6ATm*3lV?@4Tb<00|5#J28sY000fEv8vq2802~hi3kn1U1{MJc3JVMq5)lo70?Gpd6vR)91<`;Cb%p>6h6w6`2UDW}3<L)h5fT%D0?L91R*3)*fdN3$01$!)#)JS8fCs>Y02G4)%7*|KfC93l02%}e76%RhfdMWD3<(hu6BNZ!#{#Yc2M)$jj{>NL3<iP-x{Ck`g9VF;015yRh6uHS1Gj(y$p93B1(1RO&42=^g8&kM0;q=o5&#l_1XY3pl!gEk01A=-6af(ug96aG02F}*c7*^Jg9V)e2@(;21NMLdkAVWHg#a6b1%eO?2>}ZX6Acs+5e5YV1OmrXjSHZT0*rzMYo!8=feWF51oi<F6oUW=felUB00@K)o{s<uf&zbq01bi#R*C=`f&y^@3JDZ}0SyBY63A7-0&xQe4#`!D3m}UEYk>hqhX4wc4toF*fd}h>1w(-c;e`%shYoas2t|Pi1cv|;fdEZ`4r+-GbddlQfdy{>34sD@wEz@_0&9g1pMwPxfB+K)2@?wu5)BlB0#5<TSB?s-jRf0*0$KnOp#Tho0pErKPl^B#ivkA#5`hH#y#Nr00y~8O5`_X!g9lZE0yPQ@3JDYw3jq-l%UQbuH3J6@%vp*GDxm@|01}M{N0I_Bf&m|j0w#h0&wvO)hXN&q027G<5rztEy8sl20VIG1{sIHdTgM5xg#=@v0u+D;+Kd7efCyr%01$};V}SwvfeQYD2!jFv&Rw+u{R0OM&s~xUIf4PUmIjuE4_W{cgAZw>0r!Fd1ON+&03-kkh5!?b1RMYqf(%io02F`%I1C996cYgo5(EYX1JGZh2-2Yrql5-VhXe161NX=P5QG8I011H&gaZlz(P6Uz%>mM3pa@=r4fv1_0)zq0hXa_u0nLI7Sb+hhlK>Qe2nhiR5r6{Qf(Q-*1Jh%p2mhc0oQ4Ik!w3J50jYut8v_af)Mc*$r2*Atp9h$P1ALJTzm^4QoCR`?2bhci6omyXf&q|%5_|&$1J-A+2SJqykhupzfCGt(0fC1ArvcY#s}U{%*lD2#=9UEhw+7~g5fFg`M}-EUg%FAX*=wQ(m5TvrlnW5729=5ir2qhj4q*Y>ZKnZL0o!ex21AGeRFDWxtp-B^5eW;251@krsR7(?qXqJz3F(Uk@|y?M004vyh64)$-EpG<D*@hdn+2hy0V{$42$2P$gciMo7Cr&rbE5@Oy$J090E7qy0}BD*b)NwQ0pWF^1ptx*h>{3$hX^nM;&-qFuayW9j}6xW<9V7KFahLwrUY7%2atycDgotty95r52LS=*eU<>T0q1?M1G#|(2!sU10qB3O19y!Fo&o8Bk^q?j>Vc&LCx`%#0qcX95I&ayAOY-!jsSlF?S-2UI)MOsgay+9?uVEMBZ~lO0q=>50A&I2iINR)g8^TF1~&omi<1Heg#b?h@{NW7O9AtZiXLT#2mk@}kAeV0i~u<S^^t-AH39aKfdDmz4Y&dKlYjs$g#aS~`IUhLPy")

theorem good00 : goodE 9 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 9 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 9 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 9 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 9 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 9 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 9 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 9 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 9 rows 2 2 = true := by decide +kernel

theorem rows_good : good 9 rows := by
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

end Uniform2752InteriorBandSieveBinsData9
