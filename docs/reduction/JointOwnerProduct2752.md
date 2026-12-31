# Owner and target averages for JointIntervals (6.2.2.10)

Fix target core R, width u = 16*2^k and d = u−1. Set h l x to
the indicator x = R.owner for l in I. Otherwise it is the
indicator x ≠ R.owner times the first endpoint factor f l x.
Define T l = 1 on I, and elsewhere the sum of f l x over x
different from R.owner divided by d. Then

    (∏ l, avg (h l)) * u^q = d^(q−|I|) * ∏ l, T l.

Multiply each average by u. On I the numerator is one and
outside it is d*T l by cancellation, since u ≥ 16. The product
of multipliers d is indexed by the complement of I, whose size
is q−|I|. This also handles no fresh labels. Take K on the
remaining columns to be a when the target core equals R, zero
otherwise. Projecting to the core in two steps gives average
a/(u*2^44) by coreSize. No helper or terminal column is tested.

Multiply these identities by the vector term V and 2^200.
The TapePrice factor becomes

    d^(q−|I|) * ((a/(u*2^44) * (∏ l, T l) * V) * 2^200).

For a draw g vanishing off the initial set I, apply startsExact
to its TapePrice bound and cancel the two positive factors.
Thus startMean is bounded by the expression inside before the
2^200 multiplier. This calculation assumes the interval cover
and the pointwise owner factorization of afterWords.
