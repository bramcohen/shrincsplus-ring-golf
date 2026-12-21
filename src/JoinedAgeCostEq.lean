import JoinedAgeCost
import JoinedAgeDotEq

namespace JoinedAge
open Finset Uniform2754.LightCost

private theorem light_eq (f : ℕ → ℕ) (n : ℕ) :
    sumTo f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sum_range_succ]

private theorem flatten (w n : ℕ) (hw : 0 < w) (f : ℕ → ℕ → ℕ) :
    (∑ j ∈ range (w*n), f (j/w) (j%w)) =
      ∑ a ∈ range n, ∑ b ∈ range w, f a b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
    have lt := mem_range.mp hi
    rw [Nat.add_comm (w*n) i, Nat.add_mul_div_left _ _ hw,
      Nat.div_eq_of_lt lt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

private theorem unpackSum (c : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ j ∈ range ((c+1)*8), f (j%(c+1)) (j/(c+1)/4) (j/(c+1)%4)) =
      ∑ s ∈ range (c+1), ∑ h ∈ range 2, ∑ t ∈ range 4, f s h t := by
  rw [flatten (c+1) 8 (by omega) (fun a b => f b (a/4) (a%4)), sum_comm]
  exact sum_congr rfl fun s _ => flatten 4 2 (by decide) (f s)

/-- Link the lightweight scalar recurrence to the packed calculation with
    independently supplied matrix words, a continuation word and a row cap. -/
theorem packedCost_eq (bits D R q k x n limit : ℕ) (M rows : ℕ → ℕ) (rev : ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ)
    (stored : ∀ e < n+1, rows e = pack bits ((k+n+1)*8) (mode (k+n) W n e))
    (back : rev = reversePack bits ((k+n+1)*8) (continuation (k+n) F))
    (bound : ∀ e < n+1, sumN (mode (k+n) W n e) ((k+n+1)*8) ≤ limit)
    (fit : sumN (arrival q n M) (n+1) * limit *
      sumN (continuation (k+n) F) ((k+n+1)*8) < 2^bits) :
    packedCost bits D R q k x n M rows rev = costN D R q k x n M W F := by
  unfold packedCost costN
  split
  · rw [block_eq_of_bound _ _ _ _ _ _ _ _ _ stored back bound fit]
    apply congrArg (D^(q-n) * R^(q-(k+n)) * ·)
    simp only [mode, continuation, arrival, billN, sumN_eq, light_eq]
    exact unpackSum (k+n) (fun s h t =>
      (∑ e ∈ range (n+1), M (e+(q+1)*(n-e)) * W e (n-e) s h t) *
        F h s (if s = k+n then 0 else t))
  · rfl

#print axioms packedCost_eq
end JoinedAge
