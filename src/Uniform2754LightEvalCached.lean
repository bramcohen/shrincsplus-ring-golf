import Uniform2754ChainRadiusProofJointShiftLightRow
import Uniform2754LightMask
import Uniform2754T2Sources
import Uniform2754LightCostBridge

/-! UNTESTED. Evaluate the full cached numerator with natural-number
loops. A zero lane does not require evaluation of its tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

def lanePay (weight : ℕ) (price : Unit → ℕ) :=
  if weight = 0 then 0 else weight * price ()

theorem lanePay_eq (weight : ℕ) (price : Unit → ℕ) :
    lanePay weight price = weight * price () := by
  unfold lanePay
  split
  · rename_i h
    rw [h, zero_mul]
  · rfl

def evalLanes (b A : ℕ) (cold hot quiet : ℕ → ℕ → ℕ)
    (fee : ℕ → ℕ → Bool → ℕ → ℕ → ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun p => _root_.Uniform2754.LightCost.sumTo (fun t =>
    if t ≤ A ∧ p+A ≤ b+t then
      _root_.Uniform2754.LightCost.sumTo (fun D => _root_.Uniform2754.LightCost.sumTo (fun k =>
        lanePay (cold (p-t) (D-k)) fun _ =>
          lanePay (hot t k) (fun _ => fee p t false D k) +
          lanePay (quiet t k) (fun _ => fee p t true D k)) (D+1)) (b-p+1)
    else 0) (p+1)) (min 25 b+1)

theorem evalLanes_eq (q : ℕ) (d : Fin 4) (z : Window) (b A : ℕ)
    (fee : ℕ → ℕ → Bool → ℕ → ℕ → ℕ) :
    evalLanes b A (coldRows q d z 0 0) (hotRows q d z 0 0) (quietRows q d z 0 0) fee =
      splitLanes q d z 0 0 b A fee := by
  simp only [evalLanes, lightSumTo_eq, lanePay_eq, splitLanes, admissibleAges, sum_filter]

open _root_.Uniform2754.LightCost (maskOf maskSum)

/-- Use the same 16 mask codes and rank loop for the basic and grouped
tariffs. Delay the row computation until its rank has positive weight. -/
def evalFeeBase (q : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun code =>
    let v := maskOf code
    _root_.Uniform2754.LightCost.sumTo (fun j =>
      lanePay (directRank (2^500) s v p (if bit then t else t-1) j) fun _ =>
        let z := neutral q d s r b A p t j
        if r = 0 then directRow z q d b m v D k else directRowG r z q d b m v D k)
      (q+1)) 16

theorem evalFeeBase_eq (q : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) :
    evalFeeBase q d m r b s A p t bit D k = unrounded q d m r b s A p t bit D k := by
  by_cases hr : r = 0
  · subst r
    rw [unrounded, if_pos rfl, directTable, maskSum]
    simp only [evalFeeBase, lightSumTo_eq, lanePay_eq, if_true]
  · rw [unrounded, if_neg hr, directTableG, maskSum]
    simp only [evalFeeBase, lightSumTo_eq, lanePay_eq, if_neg hr]

def evalFee (R q : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) :=
  let v := evalFeeBase q d m r b s A p t bit D k
  v * R + if v = 0 then 0 else feeDen q

theorem evalFee_eq (R q : ℕ) (d : Fin 4) (m : Mask) (r b s A : ℕ) :
    evalFee R q d m r b s A = feeUpper R q d m r b s A := by
  funext p t bit D k
  simp only [evalFee, evalFeeBase_eq, feeUpper]

#print axioms evalFee_eq

def evalCached (R q : ℕ) (d : Fin 4) (z : Window) (s : ℕ) (m : Mask) (r : ℕ) :=
  evalLanes (q-z.k) z.x (coldRows q d z 0 0) (hotRows q d z 0 0) (quietRows q d z 0 0)
    (evalFee R q d m r (q-z.k) s z.x)

theorem evalCached_eq (R q : ℕ) (d : Fin 4) (z : Window) (s : ℕ) (m : Mask) (r : ℕ) :
    evalCached R q d z s m r = cachedUpper R q d z s m r := by
  rw [evalCached, evalFee_eq, evalLanes_eq, cachedUpper]

#print axioms evalCached_eq
/-- Share the row calculation across masks. The original direct rank
must be retained because the cube rank is only an upper bound. -/
def evalJoinedBase (q : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun j =>
    WideFinal.joinedRow r (neutral q d s r b A p t j) q d b m D k
      (fun v => directRank (2^500) s v p (if bit then t else t-1) j))
    (min q (s+p)+1)

theorem evalJoinedBase_eq (q : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) :
    evalJoinedBase q d m r b s A p t bit D k = unrounded q d m r b s A p t bit D k := by
  simp only [evalJoinedBase, lightSumTo_eq, WideFinal.joinedRowEq]
  rw [sum_comm]
  by_cases hr : r = 0
  · subst r
    simp only [unrounded, if_true, directTable]
    refine sum_congr rfl fun v _ => sum_subset (range_mono (by omega)) ?_
    intro j hj outside
    simp only [mem_range] at hj outside
    rw [directRank, if_neg (by omega), zero_mul]
  · simp only [unrounded, if_neg hr, directTableG]
    refine sum_congr rfl fun v _ => sum_subset (range_mono (by omega)) ?_
    intro j hj outside
    simp only [mem_range] at hj outside
    rw [directRank, if_neg (by omega), zero_mul]

#print axioms evalJoinedBase_eq

def evalJoinedFee (R q : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) :=
  let v := evalJoinedBase q d m r b s A p t bit D k
  v * R + if v = 0 then 0 else feeDen q

theorem evalJoinedFee_eq (R q : ℕ) (d : Fin 4) (m : Mask) (r b s A : ℕ) :
    evalJoinedFee R q d m r b s A = feeUpper R q d m r b s A := by
  funext p t bit D k
  simp only [evalJoinedFee, evalJoinedBase_eq, feeUpper]

def evalJoinedCached (R q : ℕ) (d : Fin 4) (z : Window) (s : ℕ) (m : Mask) (r : ℕ) :=
  evalLanes (q-z.k) z.x (coldRows q d z 0 0) (hotRows q d z 0 0) (quietRows q d z 0 0)
    (evalJoinedFee R q d m r (q-z.k) s z.x)

theorem evalJoinedCached_eq (R q : ℕ) (d : Fin 4) (z : Window) (s : ℕ) (m : Mask) (r : ℕ) :
    evalJoinedCached R q d z s m r = cachedUpper R q d z s m r := by
  rw [evalJoinedCached, evalJoinedFee_eq, evalLanes_eq, cachedUpper]

#print axioms evalJoinedCached_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
