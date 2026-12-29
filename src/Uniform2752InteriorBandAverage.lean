import Mathlib

/-! Bound the product of up to four small prices by the tariff's
integer average of equal powers. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
set_option autoImplicit false

theorem two (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
  zify
  nlinarith only [sq_nonneg ((a : ℤ) - b)]

theorem three (a b c : ℕ) : 3*a*b*c ≤ a^3+b^3+c^3 := by
  have h : (0 : ℤ) ≤ ((a : ℤ)+b+c) *
      (((a : ℤ)-b)^2 + ((b : ℤ)-c)^2 + ((c : ℤ)-a)^2) := by positivity
  zify
  nlinarith only [h]

theorem four (a b c d : ℕ) : 4*a*b*c*d ≤ a^4+b^4+c^4+d^4 := by
  nlinarith only [two (a*b) (c*d),two (a^2) (b^2),two (c^2) (d^2)]

theorem average (ys : List ℕ) (ne : ys ≠ []) (len : ys.length ≤ 4) :
    12 * ys.prod ≤ (12 / ys.length) * (ys.map fun a => a^ys.length).sum := by
  match ys with
  | [] => contradiction
  | [a] => simp
  | [a,b] =>
    norm_num
    nlinarith only [two a b]
  | [a,b,c] =>
    norm_num
    nlinarith only [three a b c]
  | [a,b,c,d] =>
    norm_num
    nlinarith only [four a b c d]
  | _ :: _ :: _ :: _ :: _ :: _ => simp at len; omega

#print axioms average
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
