import Uniform2752FinalPProductCellCommon
import ShrinkCarry2752

/-! Shrink2752.md, Checking the stored pair. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainCompact
open _root_.Alias29.Radix (unpack encode extract clipEntry shiftEntry)
open ShrinkCarry2752 (fits lane monotone48)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16000

def quickPair (tp : ℕ × ℕ) : Bool :=
  decide (tp.1 < R144) &&
  decide (tp.2 % R144^4 = tp.1 * rep144 4) &&
  decide ((tp.2 >>> (144*52)) % R144^20 = fieldAt 144 tp.2 51 * rep144 20) &&
  fits 144 48 (tp.2 / 2^432) (tp.2 / 2^576)

theorem repeatedField (z m i : ℕ) (hz : z < R144) (hi : i < m) :
    unpack R144 (z * rep144 m) i = z := by
  rw [rep144_eq_encode]
  have he : z * encode R144 m (fun _ => 1) = encode R144 m (fun _ => z) := by
    unfold encode
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact extract R144 (by unfold R144; decide) m _ (fun _ _ => hz) i hi

theorem quickPadding (tp : ℕ × ℕ) (h : quickPair tp = true) (k : ℕ) (hk : k < 72) :
    fieldAt 144 tp.2 k = pairLane tp (if k < 4 then 0 else min 48 (k-3)) := by
  simp only [quickPair,Bool.and_eq_true,decide_eq_true_eq] at h
  by_cases lo : k < 4
  · rw [if_pos lo,fieldAt_eq]
    change unpack R144 tp.2 k = tp.1
    rw [← clipEntry R144 _ 4 k lo,h.1.1.2]
    exact repeatedField _ _ _ h.1.1.1 lo
  rw [if_neg lo]
  by_cases mid : k < 52
  · rw [min_eq_right (by omega),pairLane,if_neg (by omega),
      show k-3+3 = k by omega]
  rw [min_eq_left (by omega)]
  change fieldAt 144 tp.2 k = fieldAt 144 tp.2 51
  have hz : fieldAt 144 tp.2 51 < R144 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hi : k-52 < 20 := by omega
  have e := repeatedField _ _ _ hz hi
  rw [← h.1.2,clipEntry R144 _ 20 _ hi,shiftEntry 144 tp.2 (k-52) 52,
    show 52+(k-52) = k by omega] at e
  rw [fieldAt_eq 144 tp.2 k]
  exact e

theorem quickMono (tp : ℕ × ℕ) (h : quickPair tp = true) (i : ℕ) (hi : i < 48) :
    pairLane tp (i+1) ≤ pairLane tp i := by
  have check := h
  rw [quickPair, Bool.and_eq_true] at check
  have e := monotone48 tp.2 check.2 i hi
  have read (k : ℕ) : lane 144 tp.2 k = fieldAt 144 tp.2 k := by
    rw [fieldAt,Nat.shiftRight_eq_div_pow,lane]
  rw [read,read] at e
  cases i with
  | zero =>
    rw [quickPadding tp h 3 (by decide)] at e
    exact e
  | succ i => exact e

def quickWellFormedAt (q : ℕ) (sBank : NatBank) (j : ℕ) (b : PairBank) (rnk : ℕ) :=
  if supportedB q j (getState sBank rnk) then quickPair (b.get rnk) else true

theorem quickWellFormedAt_sound (q : ℕ) (sBank : NatBank) (j : ℕ) (b : PairBank) (rnk : ℕ)
    (h : quickWellFormedAt q sBank j b rnk = true) :
    checkWellFormedAt q sBank j b rnk = true := by
  unfold quickWellFormedAt at h
  unfold checkWellFormedAt
  dsimp only
  split
  next hs =>
    rw [if_pos hs] at h
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    refine ⟨⟨?_,quickMono _ h⟩,quickPadding _ h⟩
    simp only [quickPair,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1
  next => rfl

#print axioms repeatedField
#print axioms quickPadding
#print axioms quickMono
#print axioms quickWellFormedAt_sound
end Uniform2754.ChainDetailed.Product.CellCommon
