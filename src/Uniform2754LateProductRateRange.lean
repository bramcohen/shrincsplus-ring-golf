import Uniform2754LateProductRateProject

namespace Uniform2754.LateProduct.Fast

/-- A bounded family of certificates, allowing the kernel to check one row at a time. -/
def Through (P : Nat → Prop) : Nat → Prop
  | 0 => P 0
  | n+1 => Through P n ∧ P (n+1)

theorem Through.at_index {P : Nat → Prop} {n k : Nat} (h : Through P n) (hk : k ≤ n) : P k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact h
  | succ n ih =>
    rw [Through] at h
    by_cases he : k = n+1
    · exact he.symm ▸ h.2
    exact ih h.1 (by omega)

abbrev RawBank := Nat → Slab
abbrev RoundedBank := Nat → Nat → Nat

def Projected (b : Nat) (raw : RawBank) (rounded : RoundedBank) (d : Nat) :=
  Through (fun k => testRow (raw d) (rounded k d) k d b = true) (28-d)

theorem Projected.sound {b u k d : Nat} {i : Bool} {raw : RawBank} {rounded : RoundedBank}
    (h : Projected b raw rounded d) (hk : k+d ≤ 28)
    (ok : ∀ e < d+1, ∀ o t, t < 3 → raw d e o t = rates u b e (d-e) i o t) :
    RateOK u b k d i (rounded k d) :=
  testRow_sound ok (Through.at_index h (show k ≤ 28-d by omega))

#print axioms Projected.sound
end Uniform2754.LateProduct.Fast
