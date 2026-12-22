import Uniform2754LightStageTwoSkip
import Uniform2754ChainWarmProofTraceStreamSupport

namespace WarmCore.Intake.Light.Stream
open Token

private theorem cutSum (f : Nat → Nat) (m r : Nat) (h : ∀ t, r ≤ t → f t = 0) :
    accumulate f (min m r) = accumulate f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < r
    · rw [Nat.min_eq_left (by omega : m+1 ≤ r)]
    rw [Nat.min_eq_right (by omega : r ≤ m)] at ih
    rw [Nat.min_eq_right (by omega : r ≤ m+1), ih, accumulate, h m (by omega), Nat.add_zero]

def narrowDot (V : Samples) (l i g F G : Nat) (A : Sheet) : Nat :=
  accumulate (fun n => if 9 < (l-n)+i then 0 else
    accumulate (fun t => Sparse.times (entries V l i g F G n t) fun _ => A n t)
      (min (n+1) (10-g))) (l+1)

theorem narrowDot_eq (s : Setup) (j : Nat) (hj : 1 < j) (q a b l i g F G : Nat) (A : Sheet) :
    narrowDot (Sparse.sample (s.state j) q a b) l i g F G A =
      skipDot (Sparse.sample (s.state j) q a b) l i g F G A := by
  unfold narrowDot skipDot
  apply Flow.accumulate_congr
  intro n
  split
  · rfl
  apply cutSum
  intro t ht
  have h : Blank (s.state j) i (g+t) :=
    support s j i (g+t) (by simp [gone, show j ≠ 0 by omega, hj, show 9 < g+t by omega])
  have hz (H : Nat) : foldAge (s.state j) q a b large (l-n) i (g+t) F (G+H) = 0 :=
    ageZero h q a b large (l-n) 0 F (G+H)
  rw [Sparse.times_eq, Sparse.sample_eq]
  apply (show ∀ x y : Nat, x = 0 → x * y = 0 from fun x y hx => by rw [hx, Nat.zero_mul])
  unfold entries
  apply accZero
  intro H
  unfold feed
  split
  · rfl
  simp only [Flow.sample, Flow.aged, Flow.memo_eq, hz H, Bits.part, Nat.zero_shiftRight,
    Nat.zero_mod, Nat.zero_add, divzero, Nat.mul_zero]

#print axioms narrowDot_eq
end WarmCore.Intake.Light.Stream
