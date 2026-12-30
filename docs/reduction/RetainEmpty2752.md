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

## Load-six evaluation design

For d=0, m=1, r=0 and q=b=D=6, all queried degrees are at most
six since 0 ≤ r' ≤ a ≤ 6 implies 6-a+r' ≤ 6 in the overlap sum.
Thus all terms read the narrow tables, the front maximum has one
candidate, and the rear uses mask 15 with limit zero. Factor the
closed calculation at the two packed words. At this degree the front
uses 310 bits per cell, indexed by 7n+i. The rear uses 322 bits per
cell, indexed by 49n+7s+i. A proposed word can be given as a sum
of shifted nonzero coefficients. Check each word once before checking
the contraction with those words. This needs two plan evaluations
and avoids reducing the plans again inside the overlap sum. For the
final contraction the seven entries T(0,i) can be checked separately
against the ledger. A calculation with supplied entries tests only
the contraction until that last equality is proved.

The transfer holds for every q ≤ 12. In the inner interval, h ≤ a
and h ≥ r' + (y − (q−a+r')), hence y−(h−r') ≤ q−a+r'.
It suffices for front and rear panels to agree on indices i ≤ n ≤ q
and the ledger charges on 0 through q. Apply congruence within
each of the three overlap sums and then to the outer dot product.
No equality on out-of-range calls is needed.

A local kernel check at load six returned the same value as the
independent integer calculation,

    1608185111003243880698329649874374766387754299736098413126474015826746637808.

Both packed-word equalities and the contraction with supplied
entries took 16.32 seconds together, with 1,708,097,536 bytes maximum
resident memory. A separate check proved the seven supplied entries
equal to the corresponding differences of the first candidate78 row.
These are individual checks of the calculation, not a width bound.

A final local probe joined the two word checks, the ledger check and
the contraction using emptyNarrow and packedTables_eq. Its conclusion
was equality of the displayed integer with

    reverseFee 6 (RimArithmetic.candidate78.take 6) (tables 6) 0 1 0 6 0 0 0 0 6

on the original tables. The proof used propext, Classical.choice and
Quot.sound. The join took 78.32 seconds including imports and used
7,880,212,480 bytes maximum resident memory. Only the general lemmas
are in the proof stack. The numerical probe tests one tariff.
