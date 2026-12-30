/-! SourceLean2752.md, Preserve separate Walk caps in one valuation. -/
namespace SourceTriple2752
set_option autoImplicit false

def base (A B C : Nat) := A+B+C+1

def pack (r a b c : Nat) := a+r*(b+r*(a+b+c))

def check (A B C p : Nat) :=
  let r := base A B C
  let a := p%r
  let b := p/r%r
  decide (p < r*(r*r)) && decide (a ≤ A) && decide (b ≤ B) &&
    decide (p/r/r-a-b ≤ C)

theorem prepend (x y r s : Nat) (hx : x < r) (hy : y < s) :
    x + r*y < r*s := by
  have h := Nat.mul_le_mul_left r hy
  rw [Nat.mul_succ] at h
  omega

theorem guard (r a b c : Nat) :
    pack r a b c < r*(r*r) ↔ a+b+c < r := by
  unfold pack
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro bad
    have t := Nat.mul_le_mul_left r (Nat.mul_le_mul_left r bad)
    rw [Nat.mul_add] at h
    omega
  · intro h
    exact prepend _ _ _ _ (by omega) (prepend _ _ _ _ (by omega) h)

theorem check_iff (A B C a b c : Nat) :
    check A B C (pack (base A B C) a b c) = true ↔ a ≤ A ∧ b ≤ B ∧ c ≤ C := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,guard]
  by_cases h : a+b+c < base A B C
  · have hr : 0 < base A B C := by omega
    have ha : a < base A B C := by omega
    have hb : b < base A B C := by omega
    simp only [pack,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hr,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,
      Nat.zero_add]
    omega
  · unfold base at *
    omega

#print axioms prepend
#print axioms guard
#print axioms check_iff
end SourceTriple2752
