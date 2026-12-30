import ShrinkGuardDot2752

/-! Shrink2752.md, Guard row traversal. -/
namespace ShrinkGuard2752
open Finset ShrinkCarry2752
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 16000

def reversePair (f : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let a := f (48-n)
    let t := reversePair f n
    (a+t.1, a+(t.2 <<< 1024))

def suffix (f : Row) (R n : ℕ) := ∑ j ∈ range n, f (49-n+j) * R^j

theorem suffix_succ (f : Row) (R n : ℕ) (hn : n < 49) :
    suffix f R (n+1) = f (48-n) + suffix f R n * R := by
  unfold suffix
  rw [sum_range_succ', sum_mul, Nat.add_comm (f (48-n))]
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [show 49-(n+1)+(j+1) = 49-n+j by omega, pow_succ, Nat.mul_assoc]
  · simp [show 49-(n+1) = 48-n by omega]

theorem reversePair_eq (f : Row) (n : ℕ) (hn : n ≤ 49) :
    reversePair f n = (suffix f 1 n, suffix f (2^1024) n) := by
  induction n with
  | zero => simp [reversePair, suffix]
  | succ n ih =>
    rw [reversePair, ih (by omega), suffix_succ f 1 n hn, suffix_succ f (2^1024) n hn]
    simp only [Nat.mul_one, Nat.shiftLeft_eq]

def readBoth (f : Row) := reversePair f 49

theorem readBoth_eq (f : Row) :
    readBoth f = (readRow f 1, readRow f (2^1024)) := by
  rw [readBoth, reversePair_eq f 49 (by decide)]
  simp only [suffix, Nat.sub_self, Nat.zero_add, readRow]

def rowTest (d : List ℕ) (fs : List Row) (p : Row) (D : ℕ) : Bool :=
  let rows := fs.map readBoth
  let a := (List.zipWith (· * ·) d (rows.map Prod.fst)).sum
  let b := (List.zipWith (· * ·) d (rows.map Prod.snd)).sum
  let v := readBoth p
  decide (a < 2^1024) && decide (D*v.1 < 2^1024) &&
    fits 1024 49 (D*v.2) b

theorem rowTest_eq (d : List ℕ) (fs : List Row) (p : Row) (D : ℕ) :
    rowTest d fs p D = test d fs p D := by
  simp only [rowTest, test, dot, List.map_map, Function.comp_def, readBoth_eq]

#print axioms suffix_succ
#print axioms reversePair_eq
#print axioms readBoth_eq
#print axioms rowTest_eq
end ShrinkGuard2752
