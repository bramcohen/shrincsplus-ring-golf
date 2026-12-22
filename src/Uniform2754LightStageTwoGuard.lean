import Uniform2754LightStageTwoSkip

/-! UNTESTED. The skipped guard of any stage `n+1`. For an occupancy `W` that vanishes for `k+i > 9` the streamed fold and
sample vanish there (`fold_big`, `sample_big`, so `bigZero_sample`), hence the guard of `Sparse.guard` may use `skipDot` in
place of `dotProd` (`guardSkip_eq`). `squareSkipN s n W` is the square scan with that guard and
`squareSkipN_test : squareSkipN s (n+1) (s.state (n+1)) = true -> s.test (n+1) = true`, using `state_succ_big` for the vanishing
of the stage state. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

theorem fold_big (W : Occupancy) (hW : ∀ k i g c F G C, 9 < k + i → W k i g c F G C = 0)
    (q a b R k i g F G : Nat) (h : 9 < k + i) : Sparse.fold W q a b R k i g F G = 0 := by
  unfold Sparse.fold
  apply Flow.accumulate_eq_zero_of
  intro c
  apply Flow.accumulate_eq_zero_of
  intro C
  rw [hW k i g c F G C h]
  simp [Sparse.times]

theorem sample_big (W : Occupancy) (hW : ∀ k i g c F G C, 9 < k + i → W k i g c F G C = 0)
    (q a b k i g F G m : Nat) (h : 9 < k + i) : Sparse.sample W q a b k i g F G m = 0 := by
  simp only [Sparse.sample, Flow.memo_eq, fold_big W hW q a b large k i g F G h]
  have p0 : Bits.part 1024 0 m = 0 := by simp [Bits.part]
  rw [p0, Nat.zero_add]
  generalize a^(q-(k+i+g)) = d
  by_cases hd : d = 0
  · subst hd
    simp
  · exact Nat.div_eq_of_lt (by omega)

theorem bigZero_sample (W : Occupancy) (hW : ∀ k i g c F G C, 9 < k + i → W k i g c F G C = 0)
    (q a b : Nat) : BigZero (Sparse.sample W q a b) :=
  fun k i g F G m h => sample_big W hW q a b k i g F G m h

def guardSkip (s : Setup) (n : Nat) (W : Occupancy) (l i : Nat) :=
  let a := (Setup.age s.u n).1
  let b := (Setup.age s.u n).2
  (List.range (s.q-l-i+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (min g 1+1)).all fun G =>
        decide (Sparse.fold W s.q a b 1 l i g F G < large) &&
          (decide (9 < l) ||
            decide (skipDot (Sparse.sample W s.q a b) l i g F G (bounds (s.stage n) l) + 2^500 ≤ large))

theorem guardSkip_eq (s : Setup) (n : Nat) (W : Occupancy)
    (hW : ∀ k i g c F G C, 9 < k + i → W k i g c F G C = 0) (l i : Nat) :
    guardSkip s n W l i = Sparse.guard s n W l i := by
  simp only [guardSkip, Sparse.guard, skipDot_of _ (bigZero_sample W hW _ _ _)]

def squareSkipN (s : Setup) (n : Nat) (W : Occupancy) : Bool :=
  (List.range (min s.q 9 + 1)).all fun l =>
    (List.range (min (s.q-l) 9 + 1)).all fun i => guardSkip s n W l i

theorem squareSkipN_eq (s : Setup) (n : Nat) (W : Occupancy)
    (hW : ∀ k i g c F G C, 9 < k + i → W k i g c F G C = 0) :
    squareSkipN s n W = squareGuard s n W := by
  simp only [squareSkipN, squareGuard, guardSkip_eq s n W hW]

theorem squareSkipN_test (s : Setup) (n : Nat) (h : squareSkipN s (n+1) (s.state (n+1)) = true) :
    s.test (n+1) = true :=
  squareGuard_next s n (by
    rw [← squareSkipN_eq s (n+1) (s.state (n+1)) (fun k i g c F G C hk => state_succ_big s n k i g c F G C hk)]
    exact h)

#print axioms sample_big
#print axioms guardSkip_eq
#print axioms squareSkipN_test
end WarmCore.Intake.Light.Stream
