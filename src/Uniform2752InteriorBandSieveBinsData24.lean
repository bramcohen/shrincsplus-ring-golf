import Uniform2752InteriorBandSieveBinsTab

/-! `bins(24)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 24`. -/

namespace Uniform2752InteriorBandSieveBinsData24
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000000


open scoped FastLit in
noncomputable def rows : Rows := eval% buildBinsRows 24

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

end Uniform2752InteriorBandSieveBinsData24
