# Certificates for the installed directional rates

Fix any width k, 4 ≤ q ≤ 28 and selected (t,e,j). Use RK, PK
and I = bandRateInputs k q (t,e,j) from InteriorBandInputs2752
at 415c12ba0. These are the rate-side checks of §6.2.2.5.4.1.8.2
in [LowBillCensus](LowBillCensus2752.md). No tariff optimization
assumption enters the certificate.

## Selection, positivity and transport

Define S n = (List.range n).foldl (step RK PK I) ⟨[],[]⟩ and
v = (S 44).sel, in [Rates](../../src/Uniform2752InteriorBandRates.lean).
The required statements are

    Cert RK PK I v
    Positive RK I
    PK.shape.length = 8
    ∀ z, Certified (I.tables z) z

For n≤44, the length of (S n).sel is min n 36. Moreover the
selection at n is a prefix of the selection at n+1. Both follow
from range_succ and foldl_append, since step appends exactly one
element for n≤35, and otherwise preserves sel. Inducting on the
distance to 44 gives (S n).sel = v.take n for n≤36. Fix a<36.
Take the entry at index a of (S (a+1)).sel. The prefix has length
a, hence this is exactly zmax of the first projections of per RK PK I
(v.take a) a. It remains the same entry in v. This is Cert, including
the length field. Use rates_of_cert to recover all 44 charge rows,
including the eight computed after the prefix has stopped growing.

For [Positive](../../src/Uniform2752InteriorBandBasicRate.lean),
I.u is 16, 32 or 64, I.q≥4, RK.u=32 and RK.alpha=2^25. At n<20,
Frame.valid_allowances gives length 20, so getD returns a member,
whose denominator is positive by the second conjunct. The list in
TariffCheck.PK has eight shapes by reduction. Finally split z.
The false goal is exactly TransportCheck.certN and the true goal
is TransportCheckG.certG. In particular this check is shared over
every selection and needs no numerical testing of transport samples.
The two sources are [ordinary](../../src/Uniform2752InteriorBandTransportCheck.lean)
and [guard](../../src/Uniform2752InteriorBandTransportCheckG.lean).

## Sharing the first allowance

With s the destination date and n = s−j, define

    E s = Frame.exitUnit t n
    Q s = if j+10 ≤ s ∧ s ≤ j+19 then f.quote t y else 0

for a site y with f.offset y=n. Then directFee I s = Q s + E s.
In the interval, unfold directFee, value and I.direct and apply
[Frame.allowance_quote](../../src/Uniform2752InteriorBandAllowances.lean).
Outside it n<10 or n>19, so the exitUnit test fails on either
branch. In particular truncated subtraction for s<j is harmless.
For a suppressed site replace both summands by zero to get ≤
by nonnegativity of the installed rational fee. The exit unit is
one only at lags 12,13 for triples and 12 through 17 otherwise.
For instance at ordinary lag 12 the combined allowance is
12027367/584073, of which only 11443294/584073 is the quote.

As in [InteriorHistory §5](InteriorHistory2752.md), A and D
consist of roots strictly before and after j respectively. Thus
(A ∪ D).erase first = A ∪ D and firstFee (A ∪ D) y = 0.
Apply the fast_transport comparison inside physical_bill to this
set and keep the directFee term of site_bill unchanged. Adding
Q and E to the physical side is justified by the identity above
and monotonicity of addition. Using only the conclusion of
physical_bill with zero firstFee would discard that reserve.
No bound of a simultaneous sum of all physical first edges by Q
is needed. The head-set payment after the matching expansion is
a distinct hypothesis. The cap for the first markers themselves
uses only s between j+1 and j+9, where directFee is zero.

This supplies the numerical schedule comparison given the offset,
suppression and first-payment hypotheses. It does not prove those
geometric or matching hypotheses.
