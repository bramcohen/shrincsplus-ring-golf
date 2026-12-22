import Uniform2754LateWeightedDot

/-! Compare an entire profile grid against the dyadic envelope.
The two multipliers include the common denominators of the charges. -/
namespace Uniform2754.EndColumn

structure Audit where
  base : ℕ
  packed : ℕ
  lhs : ℕ
  rhs : ℕ
  u : ℕ
  v : ℕ
  w : ℕ

namespace Audit
variable (D : Audit)

def value (n a h z : ℕ) :=
  D.packed * poly D.base a h z n / D.base^n % D.base

def test (n a h z : ℕ) : Bool :=
  decide (a < h+z) ||
    decide (D.lhs * D.value n a h z * 4096^(a+h+z) ≤ D.rhs * D.u^a * D.v^h * D.w^z)

def check (n : ℕ) : Bool :=
  (List.range (n+1)).all fun a =>
    (List.range 4).all fun h =>
      (List.range 2).all fun z => D.test n a h z

theorem bound {n a h z : ℕ} (ck : D.check n) (ha : a ≤ n) (hh : h < 4) (hz : z < 2)
    (ok : h+z ≤ a) :
    D.lhs * D.value n a h z * 4096^(a+h+z) ≤ D.rhs * D.u^a * D.v^h * D.w^z := by
  have pa := List.all_eq_true.mp ck a (List.mem_range.mpr (by omega))
  have ph := List.all_eq_true.mp pa h (List.mem_range.mpr hh)
  have pz := List.all_eq_true.mp ph z (List.mem_range.mpr hz)
  simpa [test,Nat.not_lt.mpr ok] using pz

#print axioms bound
end Audit
end Uniform2754.EndColumn
