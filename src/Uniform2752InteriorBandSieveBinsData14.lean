import BinDifferences2752

/-! `bins(14)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 14`. -/

namespace Uniform2752InteriorBandSieveBinsData14
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 14 5003 "1Hw%X7@z<G2gFYf6c!E>7J>i<01}G;2LKVB00;pG3C#cs0RRDx01N;Wga8cz#ZjC9(Eta700R%kQ4|&v6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01CbU5CH)Og#Z!(0R@c!6ovo^2n7rT3j+!Q$5Vg-9fJYAfdRAt5{du`f&r%j5)%=g01JfyVu1h+fB*;X01pBH4FQAz5&{4L42S>~hyWl43=0a#RSp)m00IC9h5!Qt$yF2+g907`5*8AR00;#U77-H^5}*JI2nh`q2@@0z3=xF@4*(2>01yBRg#Zx%3zz^B01Acx695Xz02BfN3<iM$KnM&C1_cQd6cG}O01X8M3IhVlSAhaBga8Bp5|97|0TB{|0y(Du42J?R?Enw}4TAs?g90Fl01N{Q3d>o&0xAQ{Srik21VV%Y5rG6sga8PD15tng1cL-Zn*a)d0vHSw6A2L#3=I|u6cP~=fC3kV01*HSm;e$03WWd@01D3l6c7Oo3keJo69xqY6cGvo0?k{41VI24g#<!}0vm+{M1lYd01>7D3<3uc34#C)0S5`@01yBTg#Zx&00DskJ^{{Mw*mbD&s~B99*F_-f(AhZ6A}~=7J>l?01|)%B#i(H01<!yCx-wEfdTh{0saCJ3=M?<5C98>01*HSg8&i%3=N0?5&#K-26KS{r-lF%01CPQ6c7Oo3JeJg5fc&y1q1^W0?=QJ0poxK?TiEY01>7D28aQJ0tXZcfCK*B01$uy(gX_(3ejP)1@!|54$@(b1?+<Z&42|Rgazk-0=57YjQ|RO0gi|O3V{L6fB=hv1H}Xr5eX6$fC0{h01*HSfC2=71%-eBqmKX*01Acx69ozu5eX6#fdDw202BxT2?`4g6A}>(fdRS$0u<9@ivyj227iVC3Wf!QfdrAG01N~N6cG{=fdRUL1eA#Y5P<;3wg3<g2Mz!Y0SgKY2@w(#6x3y}0j2@fWsd=-g$Ia&1#pW13WEc0i2w=!5r_qAfB~+60YLy1f&+Ad0H}Zgrh@<yfB~k501^NafC9aO0g{FQ695X502B}k2>}ZX6Acs+5e5YV1OnD)jR!!E0g{3PVWk0*fd@f>0_*`36oUW=fe2l#00@Htf&vN&6oCM$0}&F}X{!N#0oZAZ2I-3det`hXhX4wc2@n7gfdt}#15|+o*o6rIhY1OR1w4TS`-cD$fdEZ`2>*%+35Ni}1q1~K1KDei2AGWk`+@;<01=@841@tGh5>1c01%4-Q2-Kw100C~S%Cw}2MG}r69E$1ZKnZM0o!eg21lU*RR9u=1b&hMRe}JpiUCZ50J0Mc4Gb0x3kebt3Jn1h6a@wZ1Ke-N1@?sks*?dhjRJ~*0EmDFd;|ds6y0&70WAUEagqh5f&lE61O<f&e*hAL367fqEr11GfCQcc6bb<ofdLx<-*ch`SD^^>h6BZu1C@dSlLZqL3IX7Cp8*E};dP(|2ZIQOkO+^40SAQwJb(c8f(4QS3jqp&0QCXlccTQlq5=?$0q}tV?|}ek0pod_30wi>d7lJogaPuA2cm%sLkklT4Gaqb3I+uP<$JFLA&>_gf(HJ82iFGx3=Inb3g&&60KNg|eW3%>i~_ZW3IGNQ0R;vG=zpREl#>9o0S5qu2q*#p>4B2~qXFuHn*&LR0HcKnb%FvO0qcXK2xy1^jD!bt0}BD{g^vJ;0qup72houM7Xj{vm<Lgd0&N2g4DX4G5CQ@4iIN7ofd-d?3t|Ea@r#oJB!vfQ0rHK8089b%jfw@ahX$en^pAuAw2A;a0rioB05$>kk%0owff8+m2F3yRlYjs&g#aZ1`IUtPfdC2")

theorem good00 : goodE 14 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 14 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 14 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 14 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 14 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 14 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 14 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 14 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 14 rows 2 2 = true := by decide +kernel

theorem rows_good : good 14 rows := by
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

end Uniform2752InteriorBandSieveBinsData14
