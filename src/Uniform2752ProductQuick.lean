import Uniform2752ProductNative
import Uniform2752ProductPacked

namespace Uniform2754.ChainDetailed.Product.Generated
open Uniform2754.ChainCompact Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2752ProductFold (row)
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Uniform2752ProductBorrow (decreasing anti enough step anti_eq step_eq)

def quickWell (q : ℕ) (sBank : NatBank) (j : ℕ) (b : PairBank) (rnk : ℕ) : Bool :=
  let s := getState sBank rnk
  if supportedB q j s then
    let tp := b.get rnk
    decide (tp.1 < R144) &&
    (decreasing tp || anti tp) &&
    (List.range 72).all (fun k =>
      decide (fieldAt 144 tp.2 k =
        pairLane tp (if k < 4 then 0 else min 48 (k - 3))))
  else true

def quickStep (q u capN : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (eBank : EdgeBank) (pOnes pMask : ℕ)
    (j : ℕ) (cur next : PairBank) (rnk : ℕ) : Bool :=
  let s := getState sBank rnk
  if supportedB q j s then
    let sh := shapeOf u j
    let ro := rawOffers q u rad quota j s
    let wtOk := ro.2.all fun tm =>
      decide (tm.2.2.2.1 ≤ 4) &&
      (eBank.get (groupIdx sh tm.2.1 s.k tm.1)).all fun e =>
        supportedB q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) &&
        e.shifts.all fun p => decide (p.1 < 20)
    let ap := stepAcc q u capN rad quota eBank pOnes pMask j next s
    let tp := cur.get rnk
    wtOk && decide (ap.1 < R144) &&
    decide (ap.1 ≤ 2 ^ 68 * pairLane tp 0) &&
    (enough ap.2 tp || step ap.2 tp)
  else true

noncomputable section

def quickTests (q u : Nat) (A : Nat → PairBank) : Bool :=
  let n := min q 9
  let S := stateByRankOf n
  let full := checkRange 0 (numStates n)
  (List.range 12).all (fun j => full (quickWell q S j (A j))) &&
  (List.range 11).all (fun j => full (quickStep q u n (rad q u) (row u q)
    S sharedEBank panelOnes panelMask j (A j) (A (j+1)))) &&
  full (checkGuardAt q S (fees q) (A 11))

theorem well_exact : quickWell = checkWellFormedAt := by
  funext q S j A i
  simp only [quickWell, anti_eq] <;> rfl

theorem step_exact : quickStep = checkStepAt := by
  funext q u n R Q S E o m j A B i
  simp only [quickStep, step_eq] <;> rfl

theorem quick_exact : quickTests = tests := by
  funext q u A
  unfold quickTests
  rw [well_exact,step_exact]
  <;> rfl

#print axioms well_exact
#print axioms step_exact
#print axioms quick_exact
end
end Uniform2754.ChainDetailed.Product.Generated
