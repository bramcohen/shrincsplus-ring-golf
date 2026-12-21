import Uniform2754LightEvalCached

/-! UNTESTED. The cold rows depend on the owner `d` only through whether `d.val <= 1`: `upperProfile` and the legal
flag set read `d` only in `if d.val <= 1 then w.z else 0`.  So the two owners of each group share the cold factor, and
the tariff needs two cold dots per active row instead of four.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section

theorem coldRows_group (n : ℕ) (d d' : Fin 4) (w : Window) (E L x y : ℕ)
    (h : d.val ≤ 1 ↔ d'.val ≤ 1) :
    coldRows n d w E L x y = coldRows n d' w E L x y := by
  have e : (if d.val ≤ 1 then w.z else 0) = (if d'.val ≤ 1 then w.z else 0) := if_congr h rfl rfl
  unfold coldRows WideFinal.choices billFlag upperProfile
  rw [e]

theorem hotRows_group (n : ℕ) (d d' : Fin 4) (w : Window) (E L x y : ℕ)
    (h : d.val ≤ 1 ↔ d'.val ≤ 1) :
    hotRows n d w E L x y = hotRows n d' w E L x y := by
  have e : (if d.val ≤ 1 then w.z else 0) = (if d'.val ≤ 1 then w.z else 0) := if_congr h rfl rfl
  unfold hotRows WideFinal.choices billFlag upperProfile
  rw [e]

theorem quietRows_group (n : ℕ) (d d' : Fin 4) (w : Window) (E L x y : ℕ)
    (h : d.val ≤ 1 ↔ d'.val ≤ 1) :
    quietRows n d w E L x y = quietRows n d' w E L x y := by
  have e : (if d.val ≤ 1 then w.z else 0) = (if d'.val ≤ 1 then w.z else 0) := if_congr h rfl rfl
  unfold quietRows WideFinal.choices billFlag upperProfile
  rw [e]

#print axioms coldRows_group
#print axioms hotRows_group
#print axioms quietRows_group
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
