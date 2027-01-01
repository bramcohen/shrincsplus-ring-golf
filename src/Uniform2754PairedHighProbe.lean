import Mathlib.Tactic.Eval
import Uniform2754PairedHighFast
namespace Alias29.PairLite.Tape.P2
set_option maxHeartbeats 80000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 700000
def g10 := fastBroad 16 10 73 (expand w11)
private def packWide10 (g : Wide) : ℕ :=
  (List.range 74).foldl (fun acc k =>
    (List.range 3).foldl (fun acc f => acc + (g f k % 2^208) * 2^(208 * (3*k + f))) acc) 0
def z10 : ℕ := eval% packWide10 g10
def blockHit (g : Wide) (z lo n : ℕ) :=
  (List.range n).all fun t => (List.range 3).all fun f =>
    decide (g f (lo+t) = read z f (lo+t))
theorem blockProof {g : Wide} {z lo n : ℕ}
    (h : blockHit g z lo n = true) (k f : ℕ) (hk : lo ≤ k) (hl : k < lo+n) (hf : f < 3) :
    g f k = read z f k := by
  have b := List.all_eq_true.mp h (k-lo) (List.mem_range.mpr (by omega))
  have c := of_decide_eq_true (List.all_eq_true.mp b f (List.mem_range.mpr hf))
  rwa [Nat.add_sub_of_le hk] at c
theorem g10Eq : g10 = wideRoll registered 16 73 1 := by
  rw [g10,fastBroadEq,terminalExact registered];rfl
theorem hit0f0 : (List.range 1).all (fun t => decide (g10 0 (0+t) = read z10 0 (0+t))) = true := by decide +kernel
#print axioms hit0f0
theorem hit0f1 : (List.range 1).all (fun t => decide (g10 1 (0+t) = read z10 1 (0+t))) = true := by decide +kernel
#print axioms hit0f1
theorem hit0f2 : (List.range 1).all (fun t => decide (g10 2 (0+t) = read z10 2 (0+t))) = true := by decide +kernel
#print axioms hit0f2
theorem exact0 (k f : ℕ) (hk : 0 ≤ k) (hl : k < 1) (hf : f < 3) :
    wideRoll registered 16 73 1 f k = read z10 f k := by
  rw [← g10Eq]
  have h : k - 0 ∈ List.range 1 := List.mem_range.mpr (by omega)
  interval_cases f
  · have c := of_decide_eq_true (List.all_eq_true.mp hit0f0 _ h)
    rwa [Nat.add_sub_of_le hk] at c
  · have c := of_decide_eq_true (List.all_eq_true.mp hit0f1 _ h)
    rwa [Nat.add_sub_of_le hk] at c
  · have c := of_decide_eq_true (List.all_eq_true.mp hit0f2 _ h)
    rwa [Nat.add_sub_of_le hk] at c
end Alias29.PairLite.Tape.P2
