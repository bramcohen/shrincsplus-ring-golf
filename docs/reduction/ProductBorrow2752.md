# A one-word comparison at the existing Product stride

The 144-bit data layout can sometimes avoid the even/odd split of
ProductWork. Use a checked sufficient condition. Retain the existing
checker as a fallback for larger operands. For natural numbers define

```lean
def flags : Nat → Nat
  | 0 => 0
  | n+1 => 2^143 + 2^144 * flags n

def borrow (n A B : Nat) : Bool :=
  decide (A ≤ B) && decide (A &&& flags n = 0) &&
    decide ((B-A) &&& flags n = 0)

theorem borrow_le (n A B : Nat) (ok : borrow n A B = true)
    (i : Nat) (hi : i < n) :
    fieldAt 144 A i ≤ fieldAt 144 B i
```

The low n digits of flags all equal 2^143. Right shift and reduction
modulo 2^144 preserve bitwise intersection. If a digit intersects this
flag in zero, it is strictly below 2^143 since it is already below
2^144. Thus A and C = B−A have no carries in their sum through these
digits. Induct on the digit index. At zero reduce modulo the base. At
the successor index use (A+C)/R = A/R+C/R since the two remainders
sum to less than R = 2^144, then use the induction hypothesis for the
shifted words. The first comparison gives A+C=B. It is essential,
as A=1 and B=0 would otherwise pass the two bit tests.

For monotonicity use A = X >>> 576 and B = X >>> 432, X the padded
page. Compare the low 48 digits and separately check that digit three
is lane zero. For a step use A the positive accumulator, B the current
48 positive lanes multiplied by 2^68. Here an additional bound below
2^76 on each output digit prevents multiplication carries. It follows
from monotonicity and the top bound. No condition is needed on digits
above the lanes of interest. If the 143-bit checks fail for any row,
the direct old lane comparisons remain an exact fallback.
