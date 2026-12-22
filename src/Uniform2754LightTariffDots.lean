import Uniform2754LightTariffGrouped
import Uniform2754LightNearWindow

/-! UNTESTED. The tariff as two triangular cold dots sharing the near-window inner sums.  `evalTariff_grouped` gives
two cold rows per active row; `coldDot_triangle` lets each cold dot use the triangular kernel `triangleJ` in place of
`tariffJ` and cuts the sum to the cold triangle, and `triangleJ_nearWindow` removes the dependence of the inner sum on
everything except `k`, `x`, `tx`.  Pure rewriting of earlier results.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

theorem evalTariff_dots (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ)
    (hq : q ≤ 28) (active : w.x ≤ q-(WideFinal.advance w E L).k) :
    evalTariff R i q inc fst w E L =
      (∑ ii ∈ range (min 25 (q-(WideFinal.advance w E L).k-(WideFinal.advance w E L).x)+1),
        ∑ jj ∈ range (q-(WideFinal.advance w E L).k-(WideFinal.advance w E L).x-ii+1),
          coldRows q 0 (WideFinal.advance w E L) 0 0 ii jj *
            (triangleJ R i q inc fst (nearWindow w) E L 0 ii jj +
              triangleJ R i q inc fst (nearWindow w) E L 1 ii jj)) +
      (∑ ii ∈ range (min 25 (q-(WideFinal.advance w E L).k-(WideFinal.advance w E L).x)+1),
        ∑ jj ∈ range (q-(WideFinal.advance w E L).k-(WideFinal.advance w E L).x-ii+1),
          coldRows q 2 (WideFinal.advance w E L) 0 0 ii jj *
            (triangleJ R i q inc fst (nearWindow w) E L 2 ii jj +
              triangleJ R i q inc fst (nearWindow w) E L 3 ii jj)) := by
  have same : ∀ d d' : Fin 4, ∀ a j, a ≤ 25 →
      a+j+(WideFinal.advance w E L).x ≤ q-(WideFinal.advance w E L).k →
      tariffJ R i q inc fst w E L d a j + tariffJ R i q inc fst w E L d' a j =
      triangleJ R i q inc fst (nearWindow w) E L d a j +
        triangleJ R i q inc fst (nearWindow w) E L d' a j := by
    intro d d' a j ha hfit
    have e1 := tariffJ_triangle R i q inc fst w E L d a j hq ha hfit
    have e2 := tariffJ_triangle R i q inc fst w E L d' a j hq ha hfit
    have n1 := congrFun (congrFun (triangleJ_nearWindow R i q inc fst w E L d) a) j
    have n2 := congrFun (congrFun (triangleJ_nearWindow R i q inc fst w E L d') a) j
    rw [e1, e2, n1, n2]
  have h0 := coldDot_triangle q 0 (WideFinal.advance w E L) hq
    (fun a j => tariffJ R i q inc fst w E L 0 a j + tariffJ R i q inc fst w E L 1 a j)
    (fun a j => triangleJ R i q inc fst (nearWindow w) E L 0 a j +
      triangleJ R i q inc fst (nearWindow w) E L 1 a j) (fun a j ha hf => same 0 1 a j ha hf) active
  have h2 := coldDot_triangle q 2 (WideFinal.advance w E L) hq
    (fun a j => tariffJ R i q inc fst w E L 2 a j + tariffJ R i q inc fst w E L 3 a j)
    (fun a j => triangleJ R i q inc fst (nearWindow w) E L 2 a j +
      triangleJ R i q inc fst (nearWindow w) E L 3 a j) (fun a j ha hf => same 2 3 a j ha hf) active
  rw [← h0, ← h2, evalTariff_grouped]
  simp only [sum_add_distrib]

#print axioms evalTariff_dots
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
