import BinDifferences2752

/-! `bins(11)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 11`. -/

namespace Uniform2752InteriorBandSieveBinsData11
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 11 7205 "1GzyC7^VOM2fITK6c!E>7J>i<01}G;2LKVB00;pG3C#cs0RREA01N;Wga8czyhWS<`v3=w00R%bMHChj6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01CbU5CH)Og#Z!(0R@%-6aWOM02KfOhX59a00{vF41oX`0s_8AfB|NM0xE$5ApjDJ011Ku6ao?x5uN}Gg#oL901bcu2krn50ssvGga8r(009h=02KfWsQ?xL3Wxw$hX5jh02u?nNe&ja00IC9m;eI<z)2Jng95Vx5*8AR00;#U77-H^5}*JI2nh`q2@@0z3=xF@4*(2>01yBRg#Zx%3zz^B01Acx695Xz02BfN3<iM$)dLI-1_gispNs$*00oKw8UO@}02=@Vr~n)Q1B?I<0s_HHfdbit00aOMkN^b%5fXy};->%%hXUE{01yBTg8&hO0)~bF6@UWQi2xV?3y1(201Kr68UPB501g4dP0s?}1H(-e6M+SbgaXBZ1(SpT2!I4yfB*!81&f;i3V{O53=|Uy5fTgy76}v*5fgv{%Y^_D01KD^5&#N?022TT*8mhA0SX2M78DZ!3<(kq3k3!d3Kjtk3keJo69xqY6cGxF02=@VrvMxS0|LZPg9V%b6omzyhXT!o1)qWd3jh(O01N^L5eb3-4gm)V<^T`?4TS&^0Syd<026`&t%U#<0RRDj0l0|(82}5U02%@c#Zk!us{zJQf(3wy0-=HkI0O?C6cHAJ0b~FYfCYw)015yRfB+|l01ANurGWyh0uc-ig#Zu$3xxm?01JZv5&;YihyW4*34sV|fdW;A022TT*8mg%0f7Rg1rieh4Gal^0;P)p8UO@^02_t^i4F=32@4Su5(WhX0~7+sQ;PzLfCib21yKMIrT_+r0x1Fq6bXO@R^tE=fd>wS01}G=iU13R02cuO0e}IglmHq94GRnk$W_4y`U3|J$yJR9>w^UtfCn6e2j+kSuK*N{01AKtD~JFJfdI~c0GomZ5Cjtu2@({50&9f;5daH-0-=Bhgn$6Ej{p(?3Wfj^1qv1s2@(^5064_}6o3cn1rrPu5(^Q41rUY+7YzXl1qK!Y2?`4g6A}>(fdWqh0u;(uiv-w!2*8E_3Wf)9fd(F<01N~N6cG{=fdWs01|f+65P<;*(f|;G29bmS5`YGaga8zT0#6PH4gd`S3knPg5fT#=%UQbuH3J6@%vp~DFNF#af(Jy401ATym5Bff01<`<KY{}LfB}dA6oLerf&jgM0xyFA5`Y3PhX4`)5`Y7lf&v?c022TTk^mF|5fXy}SFr#T5DEza3k(wt6cP~z1p@>E&0CELu#N&1f&_V`0u_M?v4I2x0TUF100@B#A=v;3gbQJU0saCC2^4_<+yfC3&Rw+u{sRXN&s~ZMH;V!IfdL7J01A{05&#i_27-YESAhn2g$x3R3=4q<+<^w0hX4|R08N1m0f`I?kpL8d1cLwxfdTlP02B!f3IPcd3lS0x6oLWd0nlHL2+@rL`GNuO01=@841@u6h5_V?01%4-oB$Gm1RAvf5P|{H3JeMf6cY;p5fag1vjNTl(qW1SV4(rd01}M_`jP?8f&lD_0mXs<z5)vk42J>4g#Z(Y0kDP$qLTm=fd(uK2@w<%0TKiT1q0J##|Qz11D&A(xqt>`i~+fT2JMXi5Q_n+2@44k6A}Rm6x3y}0i^-eWs(P)f&pZf1#pE7z5o(~49%ngrGfz301Jo!BmfGA027M?X#f;~3N?WPOMnbi3lS0&3IP)Z1_T4vXQBr~p$r>@1ulmJLW=`Ro&XS!0fB)FAOi{k*J-N(eF4~Mpa$rJ3yhEpmV^O)hXVGt0ey!6!hs6?0oiM#2A7}$`i2CvqXw6a0a<|vP=N%50t(t~rvX&~+ijl)MT7#}kqUs81b3MMUVs3qfdsRH4;TXk1Ke+~1@x5%*r^5dfCAZo3*dqZf&txeqYf4U-f^J?q?QB@p9Q3c1z-gM1qKA)bD{-Rivb#l2@0hM@&Eva3ycBab)NwR0pWF<1q6rz1&{{4j0FUT44#7m4gunKqXf602my))NB{tY3f%(>0pod_0N(-Rd7A`goB-d03r>U)^#SF3!UP<L3OxbleU|{a0q1?21Im&CoreZM0qB3O1BZ<SwgKsZk{0{{>Vc*MHirse0qcX90{oW+IRWg2jsSlF?S-KSw1NQy0q%#G4tR?IX#wwviU4H+@QIQQgoXpz0t)eqlMKFv08jz)jfMbB0rQQD3)qJVrUCSigaH(a06GEnk%9m=0rruC0sMvu?*aFdfB-Fp03-qVm4z36")

theorem good00 : goodE 11 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 11 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 11 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 11 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 11 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 11 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 11 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 11 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 11 rows 2 2 = true := by decide +kernel

theorem rows_good : good 11 rows := by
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

end Uniform2752InteriorBandSieveBinsData11
