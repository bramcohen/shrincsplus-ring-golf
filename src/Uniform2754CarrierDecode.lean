import Uniform2754CarrierPackedRoll

/-! Decode a compact dyadic coefficient row into an integer polynomial.
The stored exponent bias clears a common denominator of 2^2048.
Only the arithmetic evaluator is intended for kernel reduction. -/
namespace Uniform2754.CarrierPacked
open Polynomial

def exponent (v e : ℕ) :=
  if v % 16 = 15 then v / 1024 % 4096 else
  if v % 16 = 14 then 0 else (e + v % 16) - 7

def advance (v : ℕ) :=
  if v % 16 = 15 then v / 4194304 else v / 1024

def value (v e : ℕ) :=
  if v % 16 = 14 then 0 else (64 + v / 16 % 64) * 2^(exponent v e)

def unpack (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, v, e => value v e + x * unpack x n (advance v) (exponent v e)

noncomputable def entries : ℕ → ℕ → ℕ → Polynomial ℕ
  | 0, _, _ => 0
  | n+1, v, e => C (value v e) + X * entries n (advance v) (exponent v e)

theorem unpack_eq (x n v e : ℕ) : unpack x n v e = (entries n v e).eval x := by
  induction n generalizing v e with
  | zero => simp [unpack,entries]
  | succ n ih => rw [unpack,entries,eval_add,eval_C,eval_mul,eval_X,ih]

theorem check_compact {P : Polynomial ℕ} {b n v : ℕ}
    (hp : P.eval 1 < base b) (hq : unpack 1 n v 0 < base b)
    (ok : check b n (P.eval (base b)) (unpack (base b) n v 0) = true)
    (j : ℕ) (hj : j < n) : P.coeff j ≤ (entries n v 0).coeff j := by
  rw [unpack_eq] at hq ok
  exact check_row hp hq ok j hj

#print axioms check_compact
end Uniform2754.CarrierPacked
