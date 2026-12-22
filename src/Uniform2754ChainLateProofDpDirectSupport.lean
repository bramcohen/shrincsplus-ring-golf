import Uniform2754ChainLateProofDpDirectProduct

namespace Uniform2754.DirectKernel
open Finset Alias29.PairLite Alias29.FastRows

/-- Missing sparse continuations are admissible exactly when their column
vanishes at every early split. -/
def supported (m : ℕ) (f : Matrix) (x : ℕ → Option ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => supported m f x n &&
    ((x n).isSome || acc (fun e => f e n) m == 0)

def fill (x : ℕ → Option ℕ) (j : ℕ) := (x j).getD 0

def checked (s m n : ℕ) (f : Matrix) (x : ℕ → Option ℕ) : Option ℕ :=
  if supported m f x n && decide (sumRows m n f * acc (fill x) n < 2^s) then
    some (product s m n f (fill x))
  else none

theorem filled {m n : ℕ} {f : Matrix} {x : ℕ → Option ℕ} {v : ℕ → ℕ}
    (h : ∀ j t, x j = some t → v j = t)
    (ok : supported m f x n = true) (e : ℕ) (he : e < m) (j : ℕ) (hj : j < n) :
    f e j * fill x j = f e j * v j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [supported, Bool.and_eq_true] at ok
    by_cases a : j < n
    · exact ih ok.1 a
    have : j = n := by omega
    subst j
    cases hx : x n with
    | some t => simp [fill, hx, h _ _ hx]
    | none =>
      have z := ok.2
      simp only [hx, Option.isSome_none, Bool.false_or, beq_iff_eq, seriesAcc] at z
      have le : f e n ≤ ∑ i ∈ range m, f i n :=
        single_le_sum (f := fun i => f i n) (fun _ _ => Nat.zero_le _) (mem_range.mpr he)
      rw [Nat.eq_zero_of_le_zero (le.trans_eq z), zero_mul, zero_mul]

theorem checked_eq {s m n z : ℕ} {f : Matrix} {x : ℕ → Option ℕ} {v : ℕ → ℕ}
    (hn : 0 < n) (h : ∀ j t, x j = some t → v j = t)
    (ok : checked s m n f x = some z) (e : ℕ) (he : e < m) :
    slice s e z = ∑ j ∈ range n, f e j * v j := by
  unfold checked at ok
  split at ok
  · rename_i hh
    rw [Bool.and_eq_true, decide_eq_true_eq] at hh
    rw [← Option.some.inj ok, product_digit hn hh.2 e he]
    exact sum_congr rfl fun j hj => filled h hh.1 e he j (mem_range.mp hj)
  contradiction

#print axioms checked_eq
end Uniform2754.DirectKernel
