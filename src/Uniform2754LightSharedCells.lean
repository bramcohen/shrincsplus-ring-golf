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

/-- The second cold group can read the first group's table at a
window with no cold budget. Only one cold mirror needs certification. -/
theorem coldRows_two_from_zero (q : ℕ) (z : Window) (E L a j : ℕ) :
    coldRows q 2 z E L a j = coldRows q 0 (zeroCold z) E L a j := by
  rw [coldRows_zeroCold q 2 (by decide)]
  simp only [coldRows, WideFinal.choices, billFlag, upperProfile, zeroCold, ite_self] <;>
    simp [show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((0 : Fin 4) : ℕ) = 0 from rfl] <;> rfl

#print axioms coldRows_two_from_zero

structure SharedCells where
  cold0 : Window → ℕ → ℕ → ℕ
  price01 : Window → ℕ → ℕ → ℕ → ℕ → ℕ
  price23 : Window → ℕ → ℕ → ℕ → ℕ → ℕ

def SharedCells.atRow (S : SharedCells) (q : ℕ) (w : Window) (x : ℕ) : CellBounds :=
  let e := x%(q+1)
  let l := x/(q+1)
  let z := WideFinal.advance w e l
  ⟨S.cold0 z, S.cold0 (zeroCold z), S.price01 (nearWindow w) e l, S.price23 (nearWindow w) e l⟩

theorem sharedCells_valid (S : SharedCells) (F : FeeTable) (i : Fin 3) (q : ℕ)
    (inc fst : Bool) (w : Window)
    (cold : ∀ z : Window, z.k+z.x ≤ q → ∀ a j, a ≤ 25 → a+j+z.x ≤ q-z.k →
      coldRows q 0 z 0 0 a j ≤ S.cold0 z a j)
    (price : ∀ v : Window, nearWindow v = v → ∀ e l, v.k+v.x+e+l ≤ q →
      ∀ a j, a ≤ 25 → a+j+v.x ≤ q-(v.k+e+l) →
      let T := tableJ F i q inc fst v e l
      T 0 a j + T 1 a j ≤ S.price01 v e l a j ∧ T 2 a j + T 3 a j ≤ S.price23 v e l a j) :
    ValidWindowBounds F i q inc fst w (S.atRow q w) := by
  intro x _ act _
  simp only [CellBounds.Valid]
  intro a ha j hj
  let z := WideFinal.advance w (x%(q+1)) (x/(q+1))
  have active : z.k+z.x ≤ q := by
    change w.k+x%(q+1)+x/(q+1)+w.x ≤ q
    omega
  have fit : a+j+z.x ≤ q-z.k := by
    change a+j+w.x ≤ q-(w.k+x%(q+1)+x/(q+1))
    omega
  have cap : a ≤ 25 := by omega
  refine ⟨cold z active a j cap fit, ?_, price (nearWindow w) rfl (x%(q+1)) (x/(q+1)) act a j cap fit⟩
  rw [coldRows_two_from_zero]
  exact cold (zeroCold z) active a j cap fit

#print axioms sharedCells_valid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
