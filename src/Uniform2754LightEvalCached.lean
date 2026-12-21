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
/-- Build adjacent sleepy values once per depth, starting with the
needed prefix of the base sequence. -/
private def sampleAt (f : ℕ → ℕ) (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => f j :: sampleAt f (j+1) n

private def adjacent (k : ℕ) (xs : List ℕ) :=
  List.zipWith (fun x y => 2048*x + (if k = 0 then 1 else 8)*y) xs xs.tail

private theorem adjacent_sample (k : ℕ) (f : ℕ → ℕ) (j len : ℕ) :
    adjacent k (sampleAt f j (len+1)) =
      sampleAt (fun i => 2048*f i + (if k = 0 then 1 else 8)*f (i+1)) j len := by
  induction len generalizing j with
  | zero => rfl
  | succ len ih =>
    exact congrArg (List.cons (2048*f j + (if k = 0 then 1 else 8)*f (j+1))) (ih (j+1))

def sleepRow (f : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, len => sampleAt f j len
  | n+1, k, len => adjacent k (sleepRow f j n (k-1) (len+1))

private theorem sleepRow_eq (f : ℕ → ℕ) (j n k len : ℕ) :
    sleepRow f j n k len = sampleAt (sleepy f n k) j len := by
  induction n generalizing k len with
  | zero => rfl
  | succ n ih =>
    rw [sleepRow, ih, adjacent_sample] <;> rfl

def sleepAt (f : ℕ → ℕ) (n k j : ℕ) := (sleepRow f j n k 1).headD 0

theorem sleepAt_eq (f : ℕ → ℕ) (n k j : ℕ) : sleepAt f n k j = sleepy f n k j := by
  rw [sleepAt, sleepRow_eq] <;> rfl

#print axioms sleepAt_eq

def evalJoinedRow (r : ℕ) (z : PhysicalSum.ChainRim.PackedRow.Cell) (q : ℕ)
    (d : Fin 4) (b : ℕ) (m : Mask) (D k : ℕ) (w : Mask → ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun a =>
    _root_.Uniform2754.LightCost.sumTo (fun j =>
      lanePay (sleepAt (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j)
        (fun _ => joinedGroup r q d b z.limit m D j a w *
          (D.factorial * z.ctx.extra.descFactorial a) * 2048^(4*q-(D+a+tailSleep z D k a))))
      (q+1)) (z.ctx.extra+1)

theorem evalJoinedRow_eq (r : ℕ) (z : PhysicalSum.ChainRim.PackedRow.Cell) (q : ℕ)
    (d : Fin 4) (b : ℕ) (m : Mask) (D k : ℕ) (w : Mask → ℕ) :
    evalJoinedRow r z q d b m D k w = joinedRow r z q d b m D k w := by
  simp only [evalJoinedRow, lightSumTo_eq, lanePay_eq, sleepAt_eq, joinedRow, sumTo_eq, multiplyEq]

#print axioms evalJoinedRow_eq

/-- Share the row calculation across masks. The original direct rank
must be retained because the cube rank is only an upper bound. -/
def evalJoinedBase (q : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun j =>
    evalJoinedRow r (neutral q d s r b A p t j) q d b m D k
      (fun v => directRank (2^500) s v p (if bit then t else t-1) j))
    (min q (s+p)+1)

theorem evalJoinedBase_eq (q : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) :
    evalJoinedBase q d m r b s A p t bit D k = unrounded q d m r b s A p t bit D k := by
  simp only [evalJoinedBase, lightSumTo_eq, evalJoinedRow_eq, WideFinal.joinedRowEq]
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
