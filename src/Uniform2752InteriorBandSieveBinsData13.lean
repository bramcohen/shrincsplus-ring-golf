import BinDifferences2752

/-! `bins(13)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 13`. -/

namespace Uniform2752InteriorBandSieveBinsData13
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 13 5671 "1HVZQ7@`0I2f<4Y6c!E>7J>i<01}G;2LKVB00;pG3C#cs0RRD-01N;Wga8cz!cCk2-v9@O00R%hO%xUr6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01CbU5CH)Og#Z!(0R@%-6aWN>02PJ+2?zxY1PcQS0>n>%0X2gG;ei3z01}D-34#I30umDuo&XDl0eXP|4S)a#?f?%001W|z01^TK0SuA=6#xr}04s<9AqET!3dK<l7PbHa00)c!0|UlU6cd92PXZDa5{m!`1rZhz6BH7l015~R4HgL#6b%d!g#Zr#421v?01Jfx5daIA01^NSh5!=)3d#T!0s#yLfdX*@3=IYafB>J202u%UiU1k_1dIR<0|NrbQ-K0!ga8Bp5|97|0TB{|0&u4Q42J?|?Enw}4TAs?g91T@02P1&Wr+Y701Ju$4FU?tRl@>g1Ibks6M+P+gaS)}1hs?!2!I2pfB*!81g)C@3V{Mr3=|Uy5fTgy76}v*5fgv{QH1~z01KD^5&#N?022TT*8mhE0SX2M78DZ!3<(kq3k3!d3Kjtk3keJo69xqY6cGvo0?Jo|1hD`Vg#@yP0#t<rw1NN&01>7D3<3uc34#C)0S5`@01yBTg#Zx&4Ge?;6M_OXg#Z=-00DskZUM_#y#g}<%vpj2j)?*(f(GIQ6A}~=7J>mJ01|)%l#Kui01<!yCx-wEfdVao0yF{<3=M?<5C98>01*HSg8&i%3=N0?5&#K-2NZz;-G%@Y01D0k6c7Oo3JeJg5fc&y1q1^W0?k{C0uz7*af}3F01>7D28aQ(0tXZcfCOjb01$x%=7j(ffC2sl3k(X*U9|?40|ySzU5y5Yg9I&r1-FC-fq(-102GY?3V;E)hyV(K0Fi(IkAegx1QQVn5)^;|_=Nxw01JQuE`SCffB>hD01^NSh5!=<3KkIw5)**{II#c}2muKS3k(wy5e<O><O2c}&|ixK_kag2h5!nN1{Z+^1)~5A1P2rm5)**|<bnkVi2x9R0NTa?5Do_p01W{P3JeJm5)%~BVY30w0n%ZQ0nUX8N`eLWivS9P1Hp*^3IGv^1@nLb)_?(302G1)#)1H>fC0{f01|)!&W8XJ01|)#`+@<wh5!=)3X%X60TB{|0rrUi6c7pt0SgQh4HOa)1_c8I0@GuS2m6izx`G3<r2)Eu2mFBpJ^>RHg8&GD2{XL_2!jEt0tyKffdIM#5fap8uK}h3)n$qYnTr9YfdJo!01A`|`T!Au1zdpxq=5xeg$e413G;ykwt)q8hX4|R08N1j>4^#Rk^mHk0NMov1qK7wXO0I#jRQ-90h|C4p#Tho0YQcVk%|Biivei>5`hD3jQ|jd0fB)8J_iXA6cYgw*J-N(eF4~MiU#SS0et`xjRf|R0eyl1#EJoQf&jJx3k?j10ds}`6A=m)3=0Vo5ef|f6BGpo1OwS?#|D^%0{Wo=X@CVyi~(7I0GNOd2m}EN6xwa40aXFpZIT8?f&mnk1bu}He*hAL3XY@!Re}Jr4GRnn77Psw2@w($3IP*=0YL%WZ=wbDp$Y7S1UrWUqK*MUjR7%%2@wMd0o`$<0WAUEai9gIg9&wz34eqEEr$YDj{z-!0ULq_Mt}<<fdLx<-*ck{R-gi0jswMv0SkcwJAnXq0pN9?3U~qGb)N+WgaSU12#$^ei2w<K0lI_?7Xk$0cdrDwl?F<Q1i66#WC#fW3=Inb3gda30N?@Sd7%VpmIEV(3ql480R;vG<$Iz8Ad3Ldkq0sX2LOc$I06CYeU|{e0q1?21JQ>7y@&-cg$a{_0(b%Ff1?ADi2$;Q0H%ZpiUSJ)>4B2~q5<lGn*&CN0HTNiO9AVHqX=P)0__704D5xD5&8k`g_{S)f(NaF4DtdB?uVEHj*A0W0q=>50A&I2iIN7chX>CA@r#oJ8HE5)0rHK8089b%jfoO*ffUPx29^QzkAeV1i~u?T^^t-AHUajLf&ey#1YH6O_mhACE`<Ok0r{1M02l")

theorem good00 : goodE 13 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 13 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 13 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 13 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 13 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 13 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 13 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 13 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 13 rows 2 2 = true := by decide +kernel

theorem rows_good : good 13 rows := by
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

end Uniform2752InteriorBandSieveBinsData13
