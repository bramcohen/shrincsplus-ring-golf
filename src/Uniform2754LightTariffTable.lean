import Uniform2754LightTariffDots
import Uniform2754LightSharedTariff

/-! UNTESTED. Table certificates for the tariff from the two triangular cold dots.  If two pointwise tables bound the
paired near sums `triangleJ d + triangleJ d'` of the groups {0,1} and {2,3} on the cold triangle, then
`tariffPrice` is at most the two cold dots against those tables (times the shared scale), so the stored table `T`
of `TableBound` only needs to dominate that value for the active rows.  Pure monotonicity on top of
`evalTariff_dots`.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

/-- The two cold dots against upper tables `U01` and `U23` for the paired near sums, times the scale. -/
def dotsUpper (q : ℕ) (w : Window) (E L : ℕ) (U01 U23 : ℕ → ℕ → ℕ) :=
  (∑ ii ∈ range (min 25 (q-(WideFinal.advance w E L).k-(WideFinal.advance w E L).x)+1),
    ∑ jj ∈ range (q-(WideFinal.advance w E L).k-(WideFinal.advance w E L).x-ii+1),
      (coldRows q 0 (WideFinal.advance w E L) 0 0 ii jj * U01 ii jj +
        coldRows q 2 (WideFinal.advance w E L) 0 0 ii jj * U23 ii jj)) *
    (4096*23120)^(q-w.k-w.x-(E+L))

theorem tariffPrice_le_dots (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ)
    (hq : q ≤ 28) (active : w.k+w.x+E+L ≤ q) (U01 U23 : ℕ → ℕ → ℕ)
    (h01 : ∀ ii jj, ii ≤ 25 → ii+jj+(WideFinal.advance w E L).x ≤ q-(WideFinal.advance w E L).k →
      triangleJ R i q inc fst (nearWindow w) E L 0 ii jj +
        triangleJ R i q inc fst (nearWindow w) E L 1 ii jj ≤ U01 ii jj)
    (h23 : ∀ ii jj, ii ≤ 25 → ii+jj+(WideFinal.advance w E L).x ≤ q-(WideFinal.advance w E L).k →
      triangleJ R i q inc fst (nearWindow w) E L 2 ii jj +
        triangleJ R i q inc fst (nearWindow w) E L 3 ii jj ≤ U23 ii jj) :
    tariffPrice R i q inc fst w E L ≤ dotsUpper q w E L U01 U23 := by
  have hx : w.x ≤ q-(WideFinal.advance w E L).k := by
    change w.x ≤ q-(w.k+E+L)
    omega
  unfold tariffPrice dotsUpper
  refine Nat.mul_le_mul_right _ ?_
  rw [evalTariff_dots R i q inc fst w E L hq hx]
  have fold : ∀ (A B : ℕ → ℕ → ℕ) (n : ℕ) (m : ℕ → ℕ),
      (∑ a ∈ range n, ∑ b ∈ range (m a), A a b) + (∑ a ∈ range n, ∑ b ∈ range (m a), B a b) =
      ∑ a ∈ range n, ∑ b ∈ range (m a), (A a b + B a b) := by
    intro A B n m
    simp only [sum_add_distrib]
  rw [fold]
  refine sum_le_sum fun ii hii => sum_le_sum fun jj hjj => ?_
  have a1 := mem_range.mp hii
  have a2 := mem_range.mp hjj
  simp only [WideFinal.advance] at a1 a2
  have fit : ii+jj+(WideFinal.advance w E L).x ≤ q-(WideFinal.advance w E L).k := by
    change ii+jj+w.x ≤ q-(w.k+E+L)
    omega
  have i25 : ii ≤ 25 := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h01 ii jj i25 fit))
    (Nat.mul_le_mul_left _ (h23 ii jj i25 fit))

theorem tableBound_of_dots (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (T : ℕ → ℕ)
    (hq : q ≤ 28) (U01 U23 : ℕ → ℕ → ℕ → ℕ → ℕ)
    (h01 : ∀ E L, w.k+w.x+E+L ≤ q → ∀ ii jj, ii ≤ 25 →
      ii+jj+(WideFinal.advance w E L).x ≤ q-(WideFinal.advance w E L).k →
      triangleJ gridUnit i q inc fst (nearWindow w) E L 0 ii jj +
        triangleJ gridUnit i q inc fst (nearWindow w) E L 1 ii jj ≤ U01 E L ii jj)
    (h23 : ∀ E L, w.k+w.x+E+L ≤ q → ∀ ii jj, ii ≤ 25 →
      ii+jj+(WideFinal.advance w E L).x ≤ q-(WideFinal.advance w E L).k →
      triangleJ gridUnit i q inc fst (nearWindow w) E L 2 ii jj +
        triangleJ gridUnit i q inc fst (nearWindow w) E L 3 ii jj ≤ U23 E L ii jj)
    (rows : ∀ x < (q+1)^2, w.k+w.x+x%(q+1)+x/(q+1) ≤ q → digitArrival i q w x ≠ 0 →
      dotsUpper q w (x%(q+1)) (x/(q+1)) (U01 (x%(q+1)) (x/(q+1))) (U23 (x%(q+1)) (x/(q+1))) ≤ T x) :
    TableBound i q inc fst w T := by
  intro x hx active nz
  exact le_trans (tariffPrice_le_dots gridUnit i q inc fst w (x%(q+1)) (x/(q+1)) hq active _ _
    (h01 _ _ active) (h23 _ _ active)) (rows x hx active nz)

#print axioms tariffPrice_le_dots
#print axioms tableBound_of_dots
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
