import BinDifferences2752

/-! `bins(30)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 30`. -/

namespace Uniform2752InteriorBandSieveBinsData30
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 30 91 "4)To-7!DW?^p6e{77h~@fdB?26cZ8=2MGWH^^p!34hQy;6c!T{76Aqc4G|O)69o(e3j+!Q_mhACCx!qk6%7Fl3kvy_0SpZW1ql-r5fTdo3IhT")

theorem good00 : goodE 30 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 30 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 30 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 30 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 30 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 30 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 30 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 30 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 30 rows 2 2 = true := by decide +kernel

theorem rows_good : good 30 rows := by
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

end Uniform2752InteriorBandSieveBinsData30
