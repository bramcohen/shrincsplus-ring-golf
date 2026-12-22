import Uniform2754LightWitnessWindow
import Uniform2754LightColdIndependence

/-! UNTESTED. Cold bounds use the advanced window, independently of
the arrival split. The second cold group also ignores z and tz. Both
price groups use only the near window and the two arrival counts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 2600000

structure SharedCells where
  cold0 : Window → ℕ → ℕ → ℕ
  cold2 : Window → ℕ → ℕ → ℕ
  price01 : Window → ℕ → ℕ → ℕ → ℕ → ℕ
  price23 : Window → ℕ → ℕ → ℕ → ℕ → ℕ

def SharedCells.atRow (S : SharedCells) (q : ℕ) (w : Window) (x : ℕ) : CellBounds :=
  let e := x%(q+1)
  let l := x/(q+1)
  let z := WideFinal.advance w e l
  ⟨S.cold0 z, S.cold2 (zeroCold z), S.price01 (nearWindow w) e l, S.price23 (nearWindow w) e l⟩

theorem sharedCells_valid (S : SharedCells) (F : FeeTable) (i : Fin 3) (q : ℕ)
    (inc fst : Bool) (w : Window) (wit : ℕ → RowWitness)
    (cold : ∀ z : Window, z.k+z.x ≤ q → ∀ a j, a ≤ 25 → a+j+z.x ≤ q-z.k →
      coldRows q 0 z 0 0 a j ≤ S.cold0 z a j)
    (warm : ∀ z : Window, z.z = 0 → z.tz = 0 → z.k+z.x ≤ q →
      ∀ a j, a ≤ 25 → a+j+z.x ≤ q-z.k → coldRows q 2 z 0 0 a j ≤ S.cold2 z a j)
    (price : ∀ v : Window, nearWindow v = v → ∀ e l, v.k+v.x+e+l ≤ q →
      ∀ a j, a ≤ 25 → a+j+v.x ≤ q-(v.k+e+l) →
      let T := tableJ F i q inc fst v e l
      T 0 a j + T 1 a j ≤ S.price01 v e l a j ∧ T 2 a j + T 3 a j ≤ S.price23 v e l a j)
    (size : ∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q → digitArrival i q w x ≠ 0 →
      (wit x).M = q-w.k-w.x-x%(q+1)-x/(q+1)) :
    ValidWindowBounds F i q inc fst w wit (S.atRow q w) := by
  intro x hx act nz
  simp only [CellBounds.Valid]
  intro a ha j hj
  have len := size x hx act nz
  let z := WideFinal.advance w (x%(q+1)) (x/(q+1))
  have active : z.k+z.x ≤ q := by
    change w.k+x%(q+1)+x/(q+1)+w.x ≤ q
    omega
  have fit : a+j+z.x ≤ q-z.k := by
    change a+j+w.x ≤ q-(w.k+x%(q+1)+x/(q+1))
    omega
  have cap : a ≤ 25 := by omega
  refine ⟨cold z active a j cap fit, ?_, price (nearWindow w) rfl (x%(q+1)) (x/(q+1)) act a j cap fit⟩
  rw [coldRows_zeroCold q 2 (by decide)]
  exact warm (zeroCold z) rfl rfl active a j cap fit

#print axioms sharedCells_valid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
