import Uniform2754IncompleteD1RowEstimate
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 1024

def chooseFast (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => chooseFast q k * (q-k) / (k+1)

def startUnit (q u k : ℕ) :=
  (2^256 * chooseFast q k * (u-1)^(q-k) + u^q-1) / u^q

def startField (q u k : ℕ) :=
  k.factorial * startUnit q u k * 2^(176-k)

/-- Pack the diagonal initial distribution with one extra field per row. -/
def diagonalWord (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => diagonalWord w f k + (f k <<< (k*w))

theorem diagonalWordEq (w : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    diagonalWord w f n = vec w n f := by
  induction n with
  | zero => simp [diagonalWord,vec,_root_.Alias29.Radix.encode]
  | succ n ih =>
    rw [diagonalWord,ih,Nat.shiftLeft_eq,Nat.mul_comm n w,pow_mul]
    unfold vec _root_.Alias29.Radix.encode
    rw [sum_range_succ]

def startRows (q u : ℕ) := diagonalWord ((2*q+2)*704) (startField q u) (q+1)

def startSmall (q u : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => startSmall q u k && Nat.blt (startField q u k) (2^544)

def startReady (q u : ℕ) :=
  startSmall q u (q+1) && checkEstimate q (q+1) 176 (startRows q u)

theorem startSmallEq {q u n : ℕ} (h : startSmall q u n = true) (i : ℕ) (hi : i < n) :
    startField q u i < 2^544 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [startSmall,Bool.and_eq_true,Nat.blt_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact h.2
    exact ih h.1 lt

#print axioms startSmallEq
#print axioms diagonalWordEq
end Uniform2754.SideEval.Wide.Thinning
