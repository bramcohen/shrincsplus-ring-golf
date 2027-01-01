# One multiplier per later retained donor date

The donor dispatch in 1b6c2425612319496d2788a0e18fea44dd1d123e
contains 648 words of 360 fields of 26 bits each. Keep the endpoint,
branch and date exact. Reuse the existing Dated and Raw.prices words.
For j < 4 the triple word is zero. At t = j all fields vanish. At
t < j only the first two may be nonzero, both 2^24 if P[t] is positive,
otherwise zero and (if P[t+1] is positive) 2^25. These cases are
checked against the full word, including the inactive branch.

For j < t < 36 take P from the 16-bit dated slots. Form ten charges
from P[t], P[t+1], P[t+9], and max(P[t+9-i],P[t+10-i]) for i = 1..7,
clamping each below by 32. Let h be the 89-bit fee at t. The first two
donor fields are ceil(charge · 2^97 / h). This is an observed integer
identity verified for these inputs. Replacing an exact denominator by
its upward rounding can otherwise change a ceiling.

Multiply the last eight charges respectively by 1,2,4,8,17,42,76,250
to obtain positive g. Each desired integer y imposes the half-open
constraint (y−1)S < g f ≤ y S with S = 2^20. Use ordinary integers
for the left inequality if y = 0. Given a common witness, the minimum
over the eight floors y S / g is at least that witness and still within
every upper bound. Thus it reproduces all ceilings. A decoder can use
this minimum even without the original witness by checking the resulting
word. It need not recover the original generating multiplier.

```lean
def roundUp (n d : Nat) := (n+d-1)/d

theorem preserve (g S a f y : Nat) (hS : 0 < S)
    (orig : roundUp (g*a) S = y) (lo : a ≤ f) (hi : g*f ≤ y*S) :
    roundUp (g*f) S = y

theorem interval (g S f y : Nat) (hS : 0 < S)
    (lo : y*S < g*f+S) (hi : g*f ≤ y*S) :
    roundUp (g*f) S = y
```

For preserve the lower bound follows by monotonicity of integer
division. The common upper bound follows from
g f + S − 1 < (y+1) S. For interval the lower inequality gives
y S ≤ g f + S − 1 directly.

Run scripts/DonorScale2752.py with the src directory at the commit
above. All 233,280 fields reproduced in 648 whole words. Therefore
every shift and mask, including a query crossing date boundaries,
returns the same result. There are 10,134 scales from 13,613,397 to
89,942,015. Append --emit to generate a single hexadecimal payload
in FrontPrices.rows order then increasing t, earliest field in the
least significant 27 bits. SHA-256 without the trailing newline is
`0c1f2c951ee7712b41c90dc55e27f5b6c833b7c61f53c0ca9e0a7bdfe61eb70a`.

Charge 68,405 hex bytes plus 16,384 B provisionally for wrapper and
decoder against the already discounted 594,962 B. Conditional saving
510,173 B, replacing the earlier delta encoding. No claim of kernel
cost or credit for donor transport. Recheck the actual tariff and menu
inequalities after substitution. The support prices can only be shared
if the decoded dates and fees are still accessible to this consumer.
