# Scalar interior route. A sufficient 75-weight contract

This is a paper refinement of g6elm's second proposal on #629
(comment 8295836706). It earns no separate size credit.

## The exact obligation

In Uniform2752InteriorParamJoint, for each k in Fin 3 and q in 4..28 put

    a(k,q) = W k q / ((16 * 2^k.val)^q * 2^200)
    Y(k,q) = pairY f k q
    C(k,q) = m(k,q) * 2^(251-t(k,q)).

Here a is rational, Y, C, m and t are natural, and the inner power in
a is over the rationals. Use the same f for all clauses. The following
implication is a sufficient replacement for the price argument of
Uniform2752CertificateJoint.liveJoint.

    ∀ k q, 4 ≤ q → q ≤ 28 →
        t(k,q) ≤ 251 ∧ a(k,q) * 2^t(k,q) ≤ m(k,q)
    ∀ q, 4 ≤ q → q ≤ 28 →
        Σ k, C(k,q) * Y(k,q) ≤ B(q)
    257 * Σ q ∈ [4,28], B(q) ≤ 572283269120 * 2^251
    ---------------------------------------------------
    257 * exactSum f ≤ 572283269120

Take B natural. Multiply each coefficient inequality by the
nonnegative Y and 2^(251-t). The exponent bound gives
2^t * 2^(251-t) = 2^251. The resulting left side is
2^251 times exactPair after reassociation. Sum first over k, then q.
Commuting the two finite sums and dropping the zero terms for
i.val+1 < 4 gives exactly the definition of exactSum. Cast the last
two integer comparisons into the rationals, use transitivity and
cancel the positive power of two. No bound on the size of Y is needed.

## Why the current numerical target suffices

For a positive a choose the least natural t with a * 2^t ≥ 512 and
take m = ceil(a * 2^t). Then

    a ≤ m / 2^t ≤ (513/512) * a.

Indeed the upward rounding adds less than one, and one is at most
a * 2^t / 512. For zero a take m = t = 0. The 75 existing rational
weight literals give t between 81 and 251 and m between 514 and 1004.
These ranges were computed with exact fractions using parse_weights
from generators/gen_pair_all75.py. For each parsed (numerator,b),
divide by b * 2^(200+(4+k.val)*q) and double until at least 512.
The least common denominator before this approximation is
78515862521 * 2^484. The rounded representation needs at most ten
bits of mantissa and eight bits of exponent per entry.

As a feasibility argument only, if the old 75 bounds hold, summing
the rounded products costs at most (513/512) * 2220768243. The
comparison fits because

    513 * 257 * 2220768243 = 292788305925363
    512 * 572283269120     = 293009033789440.

Choose each B(q) equal to its exact integer sum. This proves existence
of suitable budgets under the old bounds. For deletion the checker
must establish the new comparisons directly. Reusing the old bounds
as proof dependencies forfeits the proposed saving. Only the first,
one-sided inequality on a is needed in the direct check. The second
inequality explains why suitable small coefficients exist.

## Hidden obligations and costs

Keep the same physical SourceCheck or LiveChecks, the cases, the
projection, the ledger-to-kernel equality and the coefficient proofs.
The liveJoint consumer already takes just this aggregate price.
CertificatePairs in Uniform2752CertificateReduced is stronger.
A sum alone cannot recover pointwise bounds. Even two unit-weight
coordinates with caps (1,1) and charges (2,0) satisfy the aggregate
and violate the first cap. A consumer still asking for PairBound
must be changed or supplied separately.

At 5e5a8d2f5 the PairAll75 modules total 92,533 raw bytes. This is
the direct gross opportunity before replacement and shaking. A
larger claim needs deletions outside those modules. In particular,
sieveCache and the 75 pairYList evaluations still occur if one only
groups by q. A dense run performs 25 three-term sums and 75 scaled
integer products plus coefficient comparisons, with up to three
evaluations in one load check. It still needs weights and all case
prices. No timing or peak memory reduction follows. To remove a
case-price producer one must supply a separate bound on the weighted
sum of those cases from the physical ledger. The unchanged final
inequality costs zero additional μG. No increment over the scalar
route or RS-22 is counted here.
