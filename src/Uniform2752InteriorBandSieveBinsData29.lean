import BinDifferences2752

/-! `bins(29)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 29`. -/

namespace Uniform2752InteriorBandSieveBinsData29
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 29 166 "1Mi6r7=i!-2l0yz6c!E>7J>i<01|=#2MH7t5)lUp00Huif&e5R2lI^-784W}6cZK_6cZK!1_=!j6cQ5!3<L`U3Ig<xfB-On06T&JH--Q_5Dftg3kvm-4i*j;4hQy;6cd2}K@b594F&}X6BH2=3j_)S0{4@G06GH{6A==H05T8xl>rS42@Dbw1_cBZ5efq")

theorem good00 : goodE 29 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 29 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 29 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 29 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 29 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 29 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 29 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 29 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 29 rows 2 2 = true := by decide +kernel

theorem rows_good : good 29 rows := by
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

end Uniform2752InteriorBandSieveBinsData29
