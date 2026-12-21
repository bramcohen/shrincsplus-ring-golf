import Uniform2754LightEvalCached
import Uniform2754LightTariffLoop

/-! UNTESTED. A mask determines its own due count. Compute that count
once instead of visiting five possible counts for each mask. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def evalTariffAt (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window)
    (E L : ℕ) (d : Fin 4) :=
  let H := fun t : Bool => if t then L else E
  let z := WideFinal.advance w E L
  _root_.Uniform2754.LightCost.sumTo (fun s =>
    _root_.Uniform2754.LightCost.sumTo (fun k =>
      let m := LightMaskList.maskOf k
      let due := Partial.due inc d m
      if d ∈ m ∧ (fst = false ∨ due.Nonempty) then
        lanePay (WideFinal.weight 5 (Event.width i) w.k H q (q-z.k) (E+L) s due m)
          (fun _ => evalJoinedCached R q d z s m due.card)
      else 0) 16) (populationSize w.k H + 1)

def evalTariff (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ) :=
  let f := evalTariffAt R i q inc fst w E L
  f 0 + f 1 + f 2 + f 3

theorem evalTariff_eq (R : ℕ) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ) :
    evalTariff R i q inc fst w E L = ∑ r ∈ range 5, V_r R i q inc fst w E L r := by
  have four : evalTariff R i q inc fst w E L =
      ∑ d : Fin 4, evalTariffAt R i q inc fst w E L d :=
    (Fin.sum_univ_four (evalTariffAt R i q inc fst w E L)).symm
  rw [four, tariff_loop, sum_comm (s := range 5)]
  refine sum_congr rfl fun d _ => ?_
  simp only [evalTariffAt, lightSumTo_eq, lanePay_eq, evalJoinedCached_eq]
  rw [sum_comm (s := range 5)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := range 5)]
  refine sum_congr rfl fun k _ => ?_
  let m := LightMaskList.maskOf k
  let r := (Partial.due inc d m).card
  have hr : r ∈ range 5 := mem_range.mpr
    (Nat.lt_succ_of_le (by simpa [r] using Finset.card_le_univ (Partial.due inc d m)))
  rw [sum_eq_single_of_mem _ hr]
  · simp [r, m]
  · intro t _ ne
    have hne : (Partial.due inc d (LightMaskList.maskOf k)).card ≠ t := Ne.symm ne
    simp [hne]

#print axioms evalTariff_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
