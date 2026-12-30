import ShrinkScale2752
import ShrinkTrieCache2752

/-! Shrink2752.md, Sparse contract trie. -/
namespace Uniform2754.ChainDetailed.Product.CellCommon.Sparse
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Uniform2754.ChainCompact
open ShrinkCarry2752
set_option exponentiation.threshold 16000
set_option maxRecDepth 24000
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

#print axioms enough_sound
#print axioms panel_eq
end Uniform2754.ChainDetailed.Product.CellCommon.Sparse
