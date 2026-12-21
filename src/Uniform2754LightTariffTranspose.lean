import Uniform2754LightEvalTariff
import Uniform2754LightLaneTranspose

/-! UNTESTED. Outer tariff sums of the T2 transpose.  The cold rows of the advanced window depend on neither the
population `s` nor the mask code `k`, so `evalTariffAt` is a sum over cold indices `(ii, jj)` of
`coldRows q d z 0 0 ii jj` times the shared factor `tariffJ`, which sums the weight times the hot kernel over `s` and
`k`.  Pure sum manipulation on top of `evalLanes_transpose`; no evaluation.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

private theorem ite_transpose {c : Prop} [Decidable c] (w : ℕ) (cold : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ)
    (I J : Finset ℕ) :
    (if c then w * ∑ i ∈ I, ∑ j ∈ J, cold i j * H i j else 0) =
      ∑ i ∈ I, ∑ j ∈ J, cold i j * (if c then w * H i j else 0) := by
  by_cases hc : c
  · simp only [if_pos hc, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · simp [hc]

private theorem comm4 (S K I J : Finset ℕ) (cold : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ s ∈ S, ∑ k ∈ K, ∑ i ∈ I, ∑ j ∈ J, cold i j * F s k i j =
      ∑ i ∈ I, ∑ j ∈ J, cold i j * ∑ s ∈ S, ∑ k ∈ K, F s k i j := by
  calc _ = ∑ s ∈ S, ∑ i ∈ I, ∑ k ∈ K, ∑ j ∈ J, cold i j * F s k i j :=
        sum_congr rfl fun s _ => sum_comm
    _ = ∑ s ∈ S, ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, cold i j * F s k i j :=
        sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ i ∈ I, ∑ s ∈ S, ∑ j ∈ J, ∑ k ∈ K, cold i j * F s k i j := sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ s ∈ S, ∑ k ∈ K, cold i j * F s k i j :=
        sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum]

def tariffJ (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ) (d : Fin 4)
    (ii jj : ℕ) : ℕ :=
  let H := fun t : Bool => if t then L else E
  let z := WideFinal.advance w E L
  _root_.Uniform2754.LightCost.sumTo (fun s =>
    _root_.Uniform2754.LightCost.sumTo (fun k =>
      let m := LightMaskList.maskOf k
      let due := Partial.due inc d m
      if d ∈ m ∧ (fst = false ∨ due.Nonempty) then
        WideFinal.weight 5 (Event.width i) w.k H q (q-z.k) (E+L) s due m *
          hotKernel (q-z.k) z.x (hotRows q d z 0 0) (quietRows q d z 0 0)
            (evalJoinedFee R q d m due.card (q-z.k) s z.x) ii jj
      else 0) 16) (populationSize w.k H + 1)

theorem evalTariffAt_transpose (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ)
    (d : Fin 4) :
    evalTariffAt R i q inc fst w E L d =
      ∑ ii ∈ range (min 25 (q-(WideFinal.advance w E L).k)+1),
        ∑ jj ∈ range (q-(WideFinal.advance w E L).k+1),
          coldRows q d (WideFinal.advance w E L) 0 0 ii jj * tariffJ R i q inc fst w E L d ii jj := by
  unfold evalTariffAt tariffJ
  simp only [lightSumTo_eq, lanePay_eq, evalJoinedCached, evalLanes_transpose, ite_transpose]
  exact comm4 _ _ _ _ _ _

#print axioms evalTariffAt_transpose
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
