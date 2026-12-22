import Uniform2754LightStageOneFold
import Uniform2754LightRootClip
import Uniform2754LightGuardClip

/-! UNTESTED. The stage one square guard without the age fold. `Sparse.fold` of `s.state 1` is the single term
`s.state 1 l i g 0 F G 0 * (a + b*1)^(q-(l+i+g))` (`foldAge_state_one`) and `Sparse.sample` of `s.state 1` is `fastSample`,
the rounded packed digit of the single term at radix `large` (`aged_state_one`). `fastGuard` is `Sparse.guard s 1 (s.state 1)`
with both replaced (`fastGuard_eq`); `squareFast s = true` gives `squareGuard s 1 (s.state 1) = true` and hence
`s.test 1 = true` through `squareGuard_next`. Together with `state_one_fast` and `rank0Fast` the occupancy values needed are the
closed root rows. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream
open Token

def fastSample (s : Setup) (a b : Nat) : Samples := fun k i g F G m =>
  let d := a^(s.q-(k+i+g))
  (Bits.part 1024 (s.state 1 k i g 0 F G 0 * (a + b*large)^(s.q-(k+i+g))) m + (d-1))/d

theorem sparse_fold_state_one (s : Setup) (a b l i g F G : Nat) :
    Sparse.fold (s.state 1) s.q a b 1 l i g F G = s.state 1 l i g 0 F G 0 * (a + b*1)^(s.q-(l+i+g)) := by
  rw [Sparse.fold_eq]
  exact foldAge_state_one s a b 1 l i g F G

theorem sparse_sample_state_one (s : Setup) (a b : Nat) :
    Sparse.sample (s.state 1) s.q a b = fastSample s a b := by
  rw [Sparse.sample_eq]
  funext k i g F G m
  simp only [Flow.sample, fastSample, aged_state_one]

def fastGuard (s : Setup) (l i : Nat) :=
  let a := (Setup.age s.u 1).1
  let b := (Setup.age s.u 1).2
  (List.range (s.q-l-i+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (min g 1+1)).all fun G =>
        decide (s.state 1 l i g 0 F G 0 * (a + b*1)^(s.q-(l+i+g)) < large) &&
          (decide (9 < l) ||
            decide (Sparse.dotProd l (entries (fastSample s a b) l i g F G) (bounds (s.stage 1) l) + 2^500 ≤ large))

theorem fastGuard_eq (s : Setup) (l i : Nat) : fastGuard s l i = Sparse.guard s 1 (s.state 1) l i := by
  simp only [fastGuard, Sparse.guard, sparse_fold_state_one, sparse_sample_state_one]

def squareFast (s : Setup) : Bool :=
  (List.range (min s.q 9 + 1)).all fun l =>
    (List.range (min (s.q-l) 9 + 1)).all fun i => fastGuard s l i

theorem squareFast_eq (s : Setup) : squareFast s = squareGuard s 1 (s.state 1) := by
  simp only [squareFast, squareGuard, fastGuard_eq]

theorem squareFast_test (s : Setup) (h : squareFast s = true) : s.test 1 = true := by
  have h' : squareGuard s (0+1) (s.state (0+1)) = true := by
    rw [← squareFast_eq]
    exact h
  exact squareGuard_next s 0 h'

#print axioms squareFast_test
end WarmCore.Intake.Light.Stream
