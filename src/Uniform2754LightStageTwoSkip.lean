import Uniform2754LightStageOneSkip

/-! UNTESTED. Clipped terms for any later stage. Every `s.state (n+1)` is a `clip`, so it vanishes for `k+i > 9`
(`state_succ_big`). For any sample `V` that vanishes there (`BigZero V`), the `entries` terms with `(l-n)+i > 9` are zero
(`entries_skip_of`), so `skipDot` equals `Sparse.dotProd` (`skipDot_of`), generalising the stage one statements to every
stage. `skipSquare` is the guard of stage `m` using the skipped dot; the bridge to `s.test m` is left to the stage that
supplies its own sample. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

def BigZero (V : Samples) : Prop := ∀ k i g F G m, 9 < k + i → V k i g F G m = 0

theorem state_succ_big (s : Setup) (n k i g c F G C : Nat) (h : 9 < k + i) :
    s.state (n+1) k i g c F G C = 0 := by
  show clip s.late (s.rank n (s.state n)) k i g c F G C = 0
  unfold clip
  rw [if_pos (by omega)]

theorem entries_skip_of (V : Samples) (hV : BigZero V) (l i g F G n t : Nat) (h : 9 < (l-n) + i) :
    entries V l i g F G n t = 0 := by
  unfold entries
  apply Flow.accumulate_eq_zero_of
  intro hh
  unfold feed
  by_cases hc : 1 < G + hh
  · rw [if_pos hc]
  · rw [if_neg hc, hV (l-n) i (g+t) F (G+hh) (n-t) h, Nat.mul_zero]

theorem skipDot_of (V : Samples) (hV : BigZero V) (l i g F G : Nat) (A : Sheet) :
    skipDot V l i g F G A = Sparse.dotProd l (entries V l i g F G) A := by
  unfold skipDot Sparse.dotProd
  apply Flow.accumulate_congr
  intro n
  by_cases hn : 9 < (l-n) + i
  · rw [if_pos hn]
    symm
    apply Flow.accumulate_eq_zero_of
    intro t
    rw [entries_skip_of V hV l i g F G n t hn]
    simp [Sparse.times]
  · rw [if_neg hn]

theorem bigZero_fast (s : Setup) (a b : Nat) : BigZero (fastSample s a b) :=
  fun k i g F G m h => fastSample_big s a b k i g F G m h

#print axioms state_succ_big
#print axioms skipDot_of
#print axioms bigZero_fast
end WarmCore.Intake.Light.Stream
