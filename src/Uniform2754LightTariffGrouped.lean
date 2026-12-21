import Uniform2754LightTariffTranspose
import Uniform2754LightColdGroup

/-! UNTESTED. Two cold dots per active row.  The four owners split into the groups {0,1} and {2,3}; within a group the
cold rows coincide (`coldRows_group`), so the shared factors add: `evalTariff` is the sum over the cold triangle of
`cold(0) * (J 0 + J 1) + cold(2) * (J 2 + J 3)`.  Pure sum manipulation.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

theorem evalTariff_grouped (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ) :
    evalTariff R i q inc fst w E L =
      ∑ ii ∈ range (min 25 (q-(WideFinal.advance w E L).k)+1),
        ∑ jj ∈ range (q-(WideFinal.advance w E L).k+1),
          (coldRows q 0 (WideFinal.advance w E L) 0 0 ii jj *
              (tariffJ R i q inc fst w E L 0 ii jj + tariffJ R i q inc fst w E L 1 ii jj) +
            coldRows q 2 (WideFinal.advance w E L) 0 0 ii jj *
              (tariffJ R i q inc fst w E L 2 ii jj + tariffJ R i q inc fst w E L 3 ii jj)) := by
  have c1 : ∀ ii jj, coldRows q 1 (WideFinal.advance w E L) 0 0 ii jj =
      coldRows q 0 (WideFinal.advance w E L) 0 0 ii jj := fun ii jj =>
    coldRows_group q 1 0 (WideFinal.advance w E L) 0 0 ii jj (by decide)
  have c3 : ∀ ii jj, coldRows q 3 (WideFinal.advance w E L) 0 0 ii jj =
      coldRows q 2 (WideFinal.advance w E L) 0 0 ii jj := fun ii jj =>
    coldRows_group q 3 2 (WideFinal.advance w E L) 0 0 ii jj (by decide)
  unfold evalTariff
  simp only [evalTariffAt_transpose, c1, c3, mul_add, sum_add_distrib]
  ring

theorem tariffPrice_grouped (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ) :
    tariffPrice R i q inc fst w E L =
      (4096*23120)^(q-w.k-w.x-(E+L)) *
      ∑ ii ∈ range (min 25 (q-(WideFinal.advance w E L).k)+1),
        ∑ jj ∈ range (q-(WideFinal.advance w E L).k+1),
          (coldRows q 0 (WideFinal.advance w E L) 0 0 ii jj *
              (tariffJ R i q inc fst w E L 0 ii jj + tariffJ R i q inc fst w E L 1 ii jj) +
            coldRows q 2 (WideFinal.advance w E L) 0 0 ii jj *
              (tariffJ R i q inc fst w E L 2 ii jj + tariffJ R i q inc fst w E L 3 ii jj)) := by
  rw [tariffPrice, evalTariff_grouped, mul_comm]

#print axioms evalTariff_grouped
#print axioms tariffPrice_grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
