import Uniform2754LightTariffTriangle

/-! UNTESTED. The near lane choices ignore the two older counts and
their tags. Share the entire inner tariff table across the cold windows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def nearWindow (w : Window) : Window := ⟨w.k, w.x, 0, 0, w.tx, 0, 0⟩

theorem choices_nearWindow (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) :
    WideFinal.choices n d w E L WideFinal.near = WideFinal.choices n 0 (nearWindow w) E L WideFinal.near := by
  ext f
  simp [WideFinal.choices, billFlag, legalFlag, WideFinal.near, nearWindow] <;> intros <;> rfl

theorem hotRows_nearWindow (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) :
    hotRows n d w E L = hotRows n 0 (nearWindow w) E L := by
  funext x y
  unfold hotRows
  rw [choices_nearWindow n d w] <;> rfl

theorem quietRows_nearWindow (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) :
    quietRows n d w E L = quietRows n 0 (nearWindow w) E L := by
  funext x y
  unfold quietRows
  rw [choices_nearWindow n d w] <;> rfl

theorem triangleJ_nearWindow (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (w : Window) (E L : ℕ) (d : Fin 4) :
    triangleJ R i q inc fst w E L d = triangleJ R i q inc fst (nearWindow w) E L d := by
  have hot : hotRows q d (WideFinal.advance w E L) 0 0 =
      hotRows q d (WideFinal.advance (nearWindow w) E L) 0 0 := by
    rw [hotRows_nearWindow q d (WideFinal.advance w E L),
      hotRows_nearWindow q d (WideFinal.advance (nearWindow w) E L)] <;> rfl
  have quiet : quietRows q d (WideFinal.advance w E L) 0 0 =
      quietRows q d (WideFinal.advance (nearWindow w) E L) 0 0 := by
    rw [quietRows_nearWindow q d (WideFinal.advance w E L),
      quietRows_nearWindow q d (WideFinal.advance (nearWindow w) E L)] <;> rfl
  funext a j
  simp only [triangleJ, hot, quiet] <;> rfl

#print axioms triangleJ_nearWindow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
