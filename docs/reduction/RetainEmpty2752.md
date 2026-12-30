# Empty last rank in the 2752 Walk tariff

## Approach and estimate

When the last rank has no active entries (s=p=y=0), its only column
is j=0. Every profile contributes its zeroth power, one. All sixteen
catalogue words therefore have low limb 2025. This predicts a single
surviving mask, code 15, priced at the full unit. For the corner b=D=q,
h=0 this would leave q+1 menu coefficients instead of 16(q+1).

## Proof and evaluation cost

Apply the certified bucket limb identity before evaluating any histogram.
The profile sum at degree zero is the cardinality of Fin 2025 and fits in
560 bits. In the signed sum a missing mask bit pairs opposite signs,
whereas mask 15 selects just the all-set term. Verify these sixteen sums
of sixteen constant signed terms and the mask codes directly. The price
has denominator 2025, so its ceiling is zero or the unit exactly.

For b=D=q, the extra count and both binomial lengths are zero. The
zeroth binomial transform reads its input at zero. Expand the correlation
at zero as the sum over indices 0 through q. The front lift has depth
zero, leaving ticket B(v,0,i). The rear has just j=0 and a depth-zero
triangle so equals price(v,0) times T(0,i). Summing masks leaves

    unit * sum_{i=0}^q B(15,0,i) T(0,i).

Apply the existing tariff ceiling once. This proof requires no reduction
of an actual packed menu or general product. At load six the resulting
scalar has seven terms. The other tariff cases are unchanged.
