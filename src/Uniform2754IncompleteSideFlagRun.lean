import Uniform2754IncompleteSideFlagSource
import Uniform2754IncompleteSideFlagDot

namespace Uniform2754.SideEval.Wide.Four.Spec
open Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

structure Run (s : Spec) (gap : ℕ) where
  plain : ℕ
  boundary : ℕ
  pass : ((s.lane gap 0 0).row 0).2.2 = true
  start : plain = (s.lane gap 0 0).vector 0 0
  add : boundary = ∑ j ∈ range (10-s.age), s.sourceAt gap j
  small : plain < 2^(s.n*512)
  bound : boundary < 2^(s.n*512)

variable {s : Spec} {gap : ℕ}

def Run.ofResult (result : Frame) (boundary : ℕ)
    (replay : Chain (segment s.cost s.batch.fits (2^76) 512 gap) s.last emptyFrame result ∧
      result.2.2 = true)
    (add : boundary = ∑ j ∈ range (10-s.age), s.sourceAt gap j)
    (small : 2^76 + tally 0 result.1 < 2^(s.n*512))
    (bound : boundary < 2^(s.n*512)) : Run s gap := by
  have rel := replayEq _ _ _ _ _ _ replay.1
  exact ⟨_,boundary,rel.1.symm.trans replay.2,congrArg Prod.fst rel.2,add,small,bound⟩

variable (R : Run s gap)

include R in
theorem Run.input (g : s.Valid) {b : ℕ} (hb : b ≤ s.last) :
    s.batch.fits b ((s.lane gap 0 0).vector b (gap+1)) = true := by
  have ready := Lane.rowReady (laneValid g (Nat.zero_le _) gap 0) hb
    (Lane.passAt R.pass hb)
  exact ready.fits _

theorem Run.boundaryDigit (g : s.Valid) (last : 1024 ≤ s.last) (i : ℕ) :
    digit 128 i R.boundary =
      ∑ j ∈ range (10-s.age), digit 128 i (s.sourceAt gap j) := by
  rw [R.add]
  refine digitSum _ _ _ (by rw [card_range]; omega) ?_
  intro j hj
  have lim : 2^(j+1) ≤ s.last := by
    rw [mem_range] at hj
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+1 ≤ 10)).trans last
  exact sourceBelow g (by positivity) (R.input g lim)

def Run.pick (k : ℕ) := if k < 4 then R.plain else R.boundary

theorem Run.pickFits (k : ℕ) : R.pick k < 2^(s.n*512) := by
  unfold pick
  split
  · exact R.small
  exact R.bound

def Run.part (y k : ℕ) := digit 128 (y*4+(k%4)) (R.pick k)

variable {gap' : ℕ} (T : Run s gap')

def Run.dot (k l : ℕ) := flagDot s.n (k%4) (l%4) (R.pick k) (T.pick l)

theorem Run.dotEq (g : s.Valid) (k l : ℕ) :
    R.dot T k l = ∑ y ∈ range s.n, R.part y k * T.part (s.last-y) l := by
  have small : s.last < 2048 := g.grid.last
  have h := flagDotEq (show 0 < s.n from Nat.succ_pos _) small
    (Nat.mod_lt k (by decide : 0 < 4)) (Nat.mod_lt l (by decide : 0 < 4))
    (R.pickFits k) (T.pickFits l)
  simpa only [n,Nat.add_sub_cancel,part,dot] using h

def Run.total :=
  R.dot T 0 0 + R.dot T 0 6 + R.dot T 1 4 + R.dot T 4 1 + R.dot T 4 7 +
  R.dot T 5 5 + R.dot T 6 0 + R.dot T 6 6 + R.dot T 7 4

def Run.chargeAt (y : ℕ) :=
  let u := R.part y
  let v := T.part (s.last-y)
  u 0*v 0 + u 0*v 6 + u 1*v 4 + u 4*v 1 + u 4*v 7 +
  u 5*v 5 + u 6*v 0 + u 6*v 6 + u 7*v 4

theorem Run.totalEq (g : s.Valid) :
    R.total T = ∑ y ∈ range s.n, R.chargeAt T y := by
  simp only [total,dotEq R T g,chargeAt,sum_add_distrib]

#print axioms Run.totalEq
#print axioms Run.ofResult
#print axioms Run.boundaryDigit
end Uniform2754.SideEval.Wide.Four.Spec
