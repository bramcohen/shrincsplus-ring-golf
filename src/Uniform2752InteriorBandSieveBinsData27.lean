import BinDifferences2752

/-! `bins(27)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 27`. -/

namespace Uniform2752InteriorBandSieveBinsData27
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 27 388 "1L=Vd7={1>2kV0l6c!E>7J>i<01}G;2LKU*02T=p6A}>z2>=1?g@yn(5C`pr6c!T{78DZ}5)=~_6cUF32mld*00jd91_=#;00{^M3<L`U3IgtjfB;2<0A+yyTmTY`00{sQh5%#;4FL=b3h#*y7Ki`>1PAbm6cd90Z2}S&5{Li@5CIGg1_cQd6cG{&1PTKJ@r!`~WrP3(01}G;1pyHfg#cXv@{NZ8SpoBnfB?LL09*hPf&f(z0SyZY3=$It1q2ik3IhW4kAncV02GA)M+_1Z2MG}X0Sycb3iXkL07C)xk%Iu74*?Ad3<(Pn6A}gm1OpWJlY#&`7Y7sx6A=;s0SyZb3i*`@4FMAj6cP&&3V{G5")

theorem good00 : goodE 27 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 27 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 27 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 27 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 27 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 27 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 27 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 27 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 27 rows 2 2 = true := by decide +kernel

theorem rows_good : good 27 rows := by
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

end Uniform2752InteriorBandSieveBinsData27
