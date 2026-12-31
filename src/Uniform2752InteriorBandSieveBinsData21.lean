import BinDifferences2752

/-! `bins(21)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 21`. -/

namespace Uniform2752InteriorBandSieveBinsData21
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 21 1727 "1J`K|7?J=22ia>56c!E>7J>i<01}G;2LKVB00;pG36=l~02G1%9|HgZ+HH~mc@PKNZ4?$06c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3xxm=0RaYs00{^M3<L`U3Ig13fB=|-0PcYR<p2_j011Ks*a8w05uN}Gg#g`w01bcu2b2I0h5-Wz4FL=b3f*xI7N7tE1P9)66cd917y=R&5{m!`1rZhz6BH7l015~R4HgL#6b%d!g#Zr#421v?5(^dq3=IYa2@@0%5(@+h0|MW3fdLVO00aOMkN^b%5fXy|8m9mZhXDeE01$-$2!#O(0pN9?0R{u%brchU0vm(?@PPs&ga8PD0iS>X1cL$_n*a)d0QVRa6A2L#3=I|m4GRej5)%dm1QZbp0|MfAg8~Nt6omo^hXDYE0t$iv3jh(O01N^L5eb3-4hjbe5dZ-V3=0b5d7A*@0pxjt0qBVU-hu-K1QQYz5f*{~djJxE0q%_e3IGv=04EX=76A<k3<(Pn6A}gm1OpTT<$H?&(trXpi~-F65u*SG4F?nn6A=;s0SyZb3g&&40;mHA4(EN10;q!ls(=DogaV_00Hy#GjQ|P>2@L@g3=|Rz5ek6-w*lyXivfp#0>Fj<3WfqxfdTW701OTX4gd`S3knPg5fT#=>4B2~r2*=Jj{v2G14DuWOo#vq4+{wa5ef_q6cZ8#1O)@@gN*|ijsTm20cD8*j|vL`2@w<u3=$LUg^vJ>0quo~0@8~Bi-G`2hX6nY1qK8I?uU*7qlW;2hyZm83=0Vn6A}Rw3h#-F0C55EiHZVYh5&H_3=Ii@1rdM&JAwdb0r88I0yu*JTnPyh5fl>(0SfYshXT0)^NouHp@IZVf&}A$08jz+kBb0L00)8ufPer>fB<j-^^t=BK>_xWg8)H+0%!mffdCqT0t^B7lYjs@iU2SH`IUkL#eo8d0s#dE")

theorem good00 : goodE 21 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 21 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 21 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 21 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 21 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 21 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 21 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 21 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 21 rows 2 2 = true := by decide +kernel

theorem rows_good : good 21 rows := by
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

end Uniform2752InteriorBandSieveBinsData21
