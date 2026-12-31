import BinDifferences2752

/-! `bins(28)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 28`. -/

namespace Uniform2752InteriorBandSieveBinsData28
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 28 265 "1MGzk7=!=<2kwUs6c!E>7J>i<01}A+2MH7t5)lUp00Hlbga9oN2k?m$784W}6cZK_6cZK{5`zE;5CH}W4G|O)69o(e3j+!Q@r!@}I)eaGfdEhd5`zE<h5%0p4FL=b3i6E(7K8u-1PAkt6cd90Ru&Q#5)%{_0SpZW1ql-r5fTdo3IhW4kAeVC02GG+M*$HMg#bqZ^^t=BLjm@YfB=ty0E!O{3keJo69xqY6cGvo0{4@H05=*E69)+q009jQ3kvy_0SyWa2@4Su5(WhX0~7")

theorem good00 : goodE 28 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 28 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 28 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 28 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 28 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 28 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 28 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 28 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 28 rows 2 2 = true := by decide +kernel

theorem rows_good : good 28 rows := by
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

end Uniform2752InteriorBandSieveBinsData28
