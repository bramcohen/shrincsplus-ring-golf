import BinDifferences2752

/-! `bins(24)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 24`. -/

namespace Uniform2752InteriorBandSieveBinsData24
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 24 917 "1K@QI7>ob{2jX`Q6c!E>7J>i<01}G;2LKV800;>b6A}>z2>=1(d5i#65C`OW6c!T{78DZ}5)=~_6cUF32mld*01X2a5fc)Z015*E1_=#;00{^M3<L`U3IgSOfB<QO0HJ{Zm;e%r011KsqXH5W5t#rBh5)Gu4FL=b3g&$d7L))21PAAR6cd90xB?Ou5{m!`1rZhz6BH7X016NR3=IYa2@@0%5(@+h0|MxOfdH_C00aOMkN^b%5fXy{n2rDpga96e0IC7$fs+8H1L}bk6M+F+gaD9%0b_&!2!H_cfB*!80b7Fr3J?Je3keJo69xqY6cGvo0_%f=0ZafCg#k^60H%ilPXH8&0Xhs469)+q009jQ3kvLoj{uAT?S+B?GKm0)f&uRY6A}~=7J>jt5CIJe3<(Pn6A}gm1OpTT?uUy2f`9>Eh5;Ui0SpZX6bTa%5&!`W3k(YHiHQNE0|yT9iH!lIg8>E!2@L@g3=|Rz5ek6-X#w$zi2&(=0C0o>fDQ)^01W{P3JeJm5)%~ijfVhO0rQQE0sIdO2>}rb3=I?$5(WeX1N4uC0nvv5MhXi72@w<u3=$Ldk%It20rruD0hoaRTm=gO4GI$!fdGmD_mhAC@qz#`3Jehm5)%sn3KaR3h5!tL03!")

theorem good00 : goodE 24 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 24 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 24 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 24 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 24 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 24 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 24 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 24 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 24 rows 2 2 = true := by decide +kernel

theorem rows_good : good 24 rows := by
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

end Uniform2752InteriorBandSieveBinsData24
