import Uniform2754LightStageOneGuard

/-! UNTESTED. Skipping the clipped terms of the stage one guard. `s.state 1` is a `clip`, so it vanishes for `k+i > 9`
(`state_one_big`), hence `fastSample` vanishes there (`fastSample_big`) and every `entries` term whose sample row `l-n` has
`(l-n)+i > 9` is zero (`entries_skip`). `skipDot` is the dot sum with those `n` replaced by `0` through an `if` guard, which a
kernel evaluation takes before extracting any packed digit; `skipDot_fast` shows it equals `Sparse.dotProd`. `squareSkip s = true`
gives `squareFast s = true` (`squareSkip_eq`) and hence `s.test 1 = true`. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem state_one_big (s : Setup) (k i g c F G C : Nat) (h : 9 < k + i) : s.state 1 k i g c F G C = 0 := by
  show clip s.late (s.rank 0 (s.state 0)) k i g c F G C = 0
  unfold clip
  rw [if_pos (by omega)]

theorem fastSample_big (s : Setup) (a b k i g F G m : Nat) (h : 9 < k + i) : fastSample s a b k i g F G m = 0 := by
  simp only [fastSample, state_one_big s k i g 0 F G 0 h, Nat.zero_mul]
  have p0 : Bits.part 1024 0 m = 0 := by simp [Bits.part]
  rw [p0, Nat.zero_add]
  generalize a^(s.q-(k+i+g)) = d
  by_cases hd : d = 0
  · subst hd
    simp
  · exact Nat.div_eq_of_lt (by omega)

theorem entries_skip (s : Setup) (a b l i g F G n t : Nat) (h : 9 < (l-n) + i) :
    entries (fastSample s a b) l i g F G n t = 0 := by
  unfold entries
  apply Flow.accumulate_eq_zero_of
  intro hh
  unfold feed
  by_cases hc : 1 < G + hh
  · rw [if_pos hc]
  · rw [if_neg hc, fastSample_big s a b (l-n) i (g+t) F (G+hh) (n-t) h, Nat.mul_zero]

def skipDot (V : Samples) (l i g F G : Nat) (A : Sheet) : Nat :=
  accumulate (fun n => if 9 < (l-n) + i then 0 else
    accumulate (fun t => Sparse.times (entries V l i g F G n t) fun _ => A n t) (n+1)) (l+1)

theorem skipDot_fast (s : Setup) (a b l i g F G : Nat) (A : Sheet) :
    skipDot (fastSample s a b) l i g F G A = Sparse.dotProd l (entries (fastSample s a b) l i g F G) A := by
  unfold skipDot Sparse.dotProd
  apply Flow.accumulate_congr
  intro n
  by_cases hn : 9 < (l-n) + i
  · rw [if_pos hn]
    symm
    apply Flow.accumulate_eq_zero_of
    intro t
    rw [entries_skip s a b l i g F G n t hn]
    simp [Sparse.times]
  · rw [if_neg hn]

def fastGuardSkip (s : Setup) (l i : Nat) :=
  let a := (Setup.age s.u 1).1
  let b := (Setup.age s.u 1).2
  (List.range (s.q-l-i+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (min g 1+1)).all fun G =>
        decide (s.state 1 l i g 0 F G 0 * (a + b*1)^(s.q-(l+i+g)) < large) &&
          (decide (9 < l) ||
            decide (skipDot (fastSample s a b) l i g F G (bounds (s.stage 1) l) + 2^500 ≤ large))

theorem fastGuardSkip_eq (s : Setup) (l i : Nat) : fastGuardSkip s l i = fastGuard s l i := by
  simp only [fastGuardSkip, fastGuard, skipDot_fast]

def squareSkip (s : Setup) : Bool :=
  (List.range (min s.q 9 + 1)).all fun l =>
    (List.range (min (s.q-l) 9 + 1)).all fun i => fastGuardSkip s l i

theorem squareSkip_eq (s : Setup) : squareSkip s = squareFast s := by
  simp only [squareSkip, squareFast, fastGuardSkip_eq]

theorem squareSkip_test (s : Setup) (h : squareSkip s = true) : s.test 1 = true :=
  squareFast_test s (by rw [← squareSkip_eq]; exact h)

#print axioms fastSample_big
#print axioms skipDot_fast
#print axioms squareSkip_test
end WarmCore.Intake.Light.Stream
