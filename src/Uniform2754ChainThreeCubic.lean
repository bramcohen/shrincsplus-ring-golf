import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.Cubic
open Finset
set_option maxHeartbeats 2500000

/-- Split an ordered sample without replacement between two disjoint pools. -/
def split (b c n : ℕ) :=
  ∑ ij ∈ antidiagonal n,
    n.choose ij.1 * b.descFactorial ij.1 * c.descFactorial ij.2

theorem split_eq (b c n : ℕ) : split b c n = (b+c).descFactorial n := by
  rw [split, Nat.descFactorial_eq_factorial_mul_choose (b+c), Nat.add_choose_eq, mul_sum]
  refine sum_congr rfl fun ⟨i,j⟩ h => ?_
  have e : i+j=n := mem_antidiagonal.mp h
  have p : n.choose i * i.factorial * j.factorial = n.factorial := by
    simpa only [show n-i=j by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n:=n) (k:=i) (by omega))
  change n.choose i * b.descFactorial i * c.descFactorial j =
    n.factorial * (b.choose i * c.choose j)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, ←p]
  ring

/-- First pick from B, then split the remaining sample of size n. -/
def first (b c n : ℕ) :=
  ∑ ij ∈ antidiagonal n,
    n.choose ij.1 * b.descFactorial (ij.1+1) * c.descFactorial ij.2

theorem first_eq (b c n : ℕ) :
    first b c n = b * (b+c-1).descFactorial n := by
  cases b with
  | zero =>
    simp [first, Nat.descFactorial_succ]
  | succ b =>
    rw [show b+1+c-1=b+c by omega, ←split_eq, split, mul_sum, first]
    refine sum_congr rfl fun ij _ => ?_
    rw [Nat.succ_descFactorial_succ]
    ring

theorem both_eq (b c n : ℕ) :
    first b c n + first c b n = (b+c).descFactorial (n+1) := by
  rw [first_eq, first_eq, Nat.add_comm c b, ←add_mul]
  cases b+c with
  | zero => simp [Nat.descFactorial_succ]
  | succ m => rw [Nat.succ_descFactorial_succ, Nat.succ_sub_one]

/-- A slice holds fixed k, A+B+C and D. Its factors common to every row,
including the prefix, D selection and scale, can be folded into the seven
coefficients. At lag two only B is eligible for the first marked pick. -/
structure Weights where
  base : Fin 4 → ℕ
  marked : Fin 3 → ℕ
  onlyB : Bool

structure Row where
  b : ℕ
  c : ℕ
  mass : ℕ

def raw (w : Weights) (r : Row) :=
  r.mass * ((∑ n : Fin 4, w.base n * split r.b r.c n.val) +
    ∑ n : Fin 3, w.marked n * (if w.onlyB then first r.b r.c n.val
      else first r.b r.c n.val + first r.c r.b n.val))

structure Moments where
  plain : Fin 4 → ℕ
  tagged : Fin 3 → ℕ

variable {ι : Type}

def collect (S : Finset ι) (r : ι → Row) : Moments where
  plain n := ∑ i ∈ S, (r i).mass * ((r i).b + (r i).c).descFactorial n.val
  tagged n := ∑ i ∈ S, (r i).mass * ((r i).b *
    ((r i).b + (r i).c - 1).descFactorial n.val)

def evaluate (w : Weights) (m : Moments) :=
  (∑ n, w.base n * m.plain n) +
    ∑ n, w.marked n * (if w.onlyB then m.tagged n else m.plain n.succ)

theorem contract (w : Weights) (S : Finset ι) (r : ι → Row) :
    (∑ i ∈ S, raw w (r i)) = evaluate w (collect S r) := by
  simp only [raw, mul_add, mul_sum, sum_add_distrib, evaluate]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    simp only [collect, mul_sum]
    exact sum_congr rfl fun i _ => by rw [split_eq, mul_left_comm]
  · rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    cases h : w.onlyB
    · simp only [Bool.false_eq_true, if_false, collect, mul_sum, Fin.val_succ]
      exact sum_congr rfl fun i _ => by rw [both_eq, mul_left_comm]
    · simp only [if_true, collect, mul_sum]
      exact sum_congr rfl fun i _ => by rw [first_eq, mul_left_comm]

#print axioms contract
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.Cubic
