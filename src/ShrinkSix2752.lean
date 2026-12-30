import ShrinkScale2752
import ShrinkWellFormed2752
import Uniform2752FinalPProductCell6_16Defs

/-! Shrink2752.md, The cap-six step without a sentinel bound. -/
namespace Uniform2754.ChainDetailed.Product.Cell6_16.Fast
open Uniform2754.ChainCompact
open ShrinkCarry2752
open Uniform2754.ChainDetailed.Product.CellCommon (quickPair quickMono quickPadding)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16000

def oldPanel (p : ℕ) (tp : ℕ × ℕ) :=
  (List.range 48).all fun i => decide (fieldAt 144 p i ≤ 2^68 * pairLane tp (i+1))

def enough (p : ℕ) (tp : ℕ × ℕ) :=
  fits 144 48 (scaled (tp.2 / 2^576)) p

theorem enough_sound (p : ℕ) (tp : ℕ × ℕ) (h : enough p tp = true) : oldPanel p tp = true := by
  simp only [oldPanel, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi
  have t := (fits_le 144 48 (scaled (tp.2 / 2^(144*4))) p h i hi).trans
    (scaled_le (tp.2 / 2^(144*4)) i hi)
  rw [lane_shift, Nat.add_comm 4] at t
  change fieldAt 144 p i ≤ 2^68 * fieldAt 144 tp.2 (i+4)
  simp only [fieldAt, Nat.shiftRight_eq_div_pow]
  exact t

def panel (p : ℕ) (tp : ℕ × ℕ) := enough p tp || oldPanel p tp

theorem panel_eq (p : ℕ) (tp : ℕ × ℕ) : panel p tp = oldPanel p tp := by
  cases h : enough p tp with
  | false => simp [panel,h]
  | true => simp [panel,h,enough_sound p tp h]

def quickWell (j : ℕ) (b : PairBank) (i : ℕ) :=
  if supportedB6 j (stateByRank6.get i) then quickPair (b.get i) else true

theorem well (j : ℕ) (b : PairBank) (lo hi : ℕ)
    (h : checkRange lo hi (quickWell j b) = true) :
    checkRange lo hi (checkWellFormedAt j b) = true := by
  simp only [checkRange,List.all_eq_true] at h ⊢
  intro d hd
  have t := h d hd
  simp only [quickWell] at t
  simp only [checkWellFormedAt]
  split
  next hs =>
    rw [if_pos hs] at t
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    refine ⟨⟨?_,quickMono _ t⟩,quickPadding _ t⟩
    simp only [quickPair,Bool.and_eq_true,decide_eq_true_eq] at t
    exact t.1.1.1
  next => rfl

def quickStep (eBank : EdgeBank) (pOnes pMask : ℕ)
    (j : ℕ) (cur next : PairBank) (rnk : ℕ) : Bool :=
  let s := stateByRank6.get rnk
  if supportedB6 j s then
    let sh := shapeOf6_16 j
    let ro := rawOffers6_16 j s
    let wtOk := ro.2.all fun tm =>
      decide (tm.2.2.2.1 ≤ 4) &&
      (eBank.get (groupIdx6 sh tm.2.1 s.k tm.1)).all fun e =>
        supportedB6 (j + 1) (nextState6 s tm.1 tm.2.2.1 e) &&
        e.shifts.all fun p => decide (p.1 < 20)
    let ap := stepAcc6_16 eBank pOnes pMask j next s
    let tp := cur.get rnk
    wtOk && decide (ap.1 < R144) &&
    decide (ap.1 ≤ 2 ^ 68 * pairLane tp 0) &&
    panel ap.2 tp
  else true

theorem quickStep_eq (e : EdgeBank) (ones mask j : ℕ) (b c : PairBank) :
    quickStep e ones mask j b c = checkStepAt e ones mask j b c := by
  funext i
  simp only [quickStep, panel_eq, oldPanel, checkStepAt]

#print axioms enough_sound
#print axioms panel_eq
#print axioms well
#print axioms quickStep_eq
end Uniform2754.ChainDetailed.Product.Cell6_16.Fast
