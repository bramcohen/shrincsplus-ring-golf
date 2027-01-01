import Mathlib.Tactic.Eval
import Uniform2754PairedHighBroad
import Alias29FastTerminalEq
namespace Alias29.PairLite.Tape.P2
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 500000

def read (z f k : ℕ) := (z >>> (208 * (3*k + f))) % 2^208
def hits (g : Wide) (z : ℕ) := (List.range 74).all (fun k =>
  (List.range 3).all (fun f => decide (g f k = read z f k)))
def cached (g : Wide) (z : ℕ) : Wide := fun f k =>
  if f<3 ∧ k<74 then read z f k else g f k

theorem exactCache {g : Wide} {z : ℕ} (h : hits g z = true) : cached g z = g := by
  funext f k
  unfold cached
  split
  · rename_i p
    have e := List.all_eq_true.mp h k (List.mem_range.mpr p.2)
    exact (of_decide_eq_true (List.all_eq_true.mp e f (List.mem_range.mpr p.1))).symm
  exact rfl

def g11 := compress (memo (fastFinish 73))
private def packWide (g : Wide) : ℕ :=
  (List.range 74).foldl (fun acc k =>
    (List.range 3).foldl (fun acc f => acc + (g f k % 2^208) * 2^(208 * (3*k + f))) acc) 0
def z11 : ℕ := eval% packWide g11
theorem terminalHit : hits g11 z11 = true := by decide +kernel
def w11 := cached g11 z11
theorem terminalExact (A : Cells) : w11 = wideRoll A 16 73 0 := by
  rw [w11,exactCache terminalHit,g11,memoEq,fastFinishEq]
  rfl
#print axioms terminalExact
end Alias29.PairLite.Tape.P2
