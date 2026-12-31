import BinDifferences2752

/-! `bins(20)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 20`. -/

namespace Uniform2752InteriorBandSieveBinsData20
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 20 2076 "1Jq>>7?c142i9i}6c!E>7J>i<01}G;2LKVB00;pG37`N902G1%DFXlj*J+dhg%AhWX%rR{6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3zPs40RaYs00{^M3<L`U3If?{fB>n30SSQt000t-011Ks^8ykR5uN}Gg#hk>01bcu2crNFh5;i84FL=b3fgTB7Nh_I1P9w~6cd91Isy_F5{m!`1rZhz6BH7l015~R4HgL#6b%d!g#Zr#421v?01Jfx5daH^01^-Z3=IYa2@@0%5(@+h0|MM{fdMvz00aOMkN^b%5fXy|Kc@f;hXELq01$-$2!#PK0o`$<0W1UFaTF7Q0%L>$7J&k5ga8PD0oZ^51cL%&n*a)d0UZn!6A2L#3=I|u6cP~=fB_tZ01<!z91jf(2@Dbw1_cBZ5efqW-*bZkQUDZ%0#k<pCWQi3f&dEu5vBkP0tXQZf&dNy2MLY<5C;GO4Gaqk;B}t?2m#@Bf&w&&0R(~ra|9C-6cHAJ0FM9?fC4&=015yRfB+|l01ANt2!R0)6cG#!76A<k3<(Pn6A}gm1OpTT;&+Px_J9J9i~<(`5vBkJhydmd2NVet5fT6a4GRnk<9V3_76S(k<avz)7J~uufC9FJ0}+4$Q2-Q;01AKvD}(?F2?-4W6ATm*3lR!|0Mh~j<$H?($bbVmh5!nN0=j_$Mw|c)4hIeZ4FL-Z3<(hu6BOosmjJ*4=Y5X=z=Z?Mf&#CL01AWwoev8M0TBue4HOd+1_T8I=zom^nT`Opf&rYB0I3QK0SOTl3Jekx>4B2~r2*=JiUUuJ0HuKdS%?4%01SZuP5}xHfC6HH0Gk2pgN_3jjR8=C0H%omkAnb0fB<L#?1hg2ivjJ0iUQJ*0E>VCKm`dA6A}Rwf&tP2?uVEHqlo}@2?-Jr6cY;p3h#-F0C55EiIW0hh5#~x0A~U5i<JU600)8vSbzXwfC3Kz@{NZBn*sBUiv`bt0`mYAfdD3f08jz+kAwlzj{rph^^t=BKmqoVf&<Wj1e*gB5e*E30EhwilY#*500)5p6bA_a3=Inb`IUqN!~_cp0R{y")

theorem good00 : goodE 20 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 20 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 20 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 20 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 20 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 20 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 20 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 20 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 20 rows 2 2 = true := by decide +kernel

theorem rows_good : good 20 rows := by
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

end Uniform2752InteriorBandSieveBinsData20
