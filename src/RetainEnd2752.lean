import RetainMarked2752
import Uniform2754LightMaskList

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open WideFinal

/-- The age sums retain the original rounded tariff at each live cell. -/
def endCells (R q : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r : ℕ) :=
  let b := q-w.k
  let A := w.x
  let f := chosenFees R q d m r b s A
  addRange (fun p => addRange (fun t =>
    if t ≤ A ∧ p+A ≤ b+t then
      addRange (fun D => addRange (fun k =>
        pay (coldRows q d w 0 0 (p-t) (D-k))
          (pay (hotRows q d w 0 0 t k) (f p t false D k) +
           pay (quietRows q d w 0 0 t k) (f p t true D k))) (D+1)) (b-p+1)
    else 0) (p+1)) (min 25 b+1)

theorem endCells_eq (R q : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r : ℕ) :
    endCells R q d w s m r = WideFinal.cached R q d w s m r := by
  simp only [endCells, addRange_eq, pay_eq, WideFinal.cached, splitLanes, admissibleAges, sum_filter]

def endMask (d : Fin 4) (inc fst : Bool) (f : Mask → ℕ) :=
  addRange (fun k =>
    let m := LightMaskList.maskOf k
    if d ∈ m then
      if fst = false ∨ (Partial.due inc d m).Nonempty then f m else 0
    else 0) 16

theorem endMask_eq (d : Fin 4) (inc fst : Bool) (f : Mask → ℕ) :
    endMask d inc fst f = ∑ m ∈ Paired.Duty.selected d inc fst, f m := by
  simp only [endMask, addRange_eq, Paired.Duty.selected, Partial.missing, sum_filter]
  rw [LightMaskList.sum_masks]

def endRow (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :=
  let H := fun a : Bool => if a then L else E
  let z := WideFinal.advance w E L
  addRange (fun s => endMask d inc fst fun m =>
    let due := Partial.due inc d m
    pay (WideFinal.weight 5 (Event.width i) w.k H q (q-z.k) (E+L) s due m)
      (applyWindow (fun v => endCells R q d v s m due.card) z))
    (populationSize w.k H + 1)

theorem endRow_eq (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    endRow R i q d inc fst w E L = WideFinal.contracted 5 R i q d inc fst w E L := by
  simp only [endRow, addRange_eq, endMask_eq, applyWindow_eq, pay_eq, endCells_eq,
    WideFinal.contracted]

def evalEnd (R : ℕ) (i : Fin 3) (q : ℕ) (fst : Bool) : Paired.Duty.Numeric.Kernel :=
  fun inc _ w =>
    addRange (fun x => pay (rowWeight q (Event.width i) w x)
      (evalTags fun d => endRow R i q d inc fst w (x%(q+1)) (x/(q+1)))) ((q+1)^2)

theorem evalEnd_eq (R : ℕ) (i : Fin 3) (q : ℕ) (fst : Bool) :
    evalEnd R i q fst = terminal R i q fst := by
  funext inc j w
  simp only [evalEnd, addRange_eq, pay_eq, evalTags_eq, endRow_eq, terminal, positions,
    fast, Finset.mul_sum]
  exact sum_comm

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
