import Uniform2754IncompleteD1StartRows
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

set_option exponentiation.threshold 2000000
set_option maxHeartbeats 80000000

def startAll (u : ℕ) : ℕ → Bool
  | 0 => true
  | q+1 => startAll u q && startReady q u

theorem startAllEq {u n : ℕ} (ok : startAll u n = true) (q : ℕ) (hq : q < n) :
    startReady q u = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [startAll,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hq) with rfl|lt
    · exact ok.2
    exact ih ok.1 lt

theorem start16 : startAll 16 29 = true := by decide +kernel
theorem start32 : startAll 32 29 = true := by decide +kernel
theorem start64 : startAll 64 29 = true := by decide +kernel

theorem startVerified {q u : ℕ} (hq : q ≤ 28) (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    startReady q u = true := by
  rcases hu with rfl|rfl|rfl
  · exact startAllEq start16 _ (Nat.lt_succ_of_le hq)
  · exact startAllEq start32 _ (Nat.lt_succ_of_le hq)
  · exact startAllEq start64 _ (Nat.lt_succ_of_le hq)

#print axioms startVerified
end Uniform2754.SideEval.Wide.Thinning
