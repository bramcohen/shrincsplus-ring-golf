# R.13.8.1.u8 — aggregate replacement charges

[Reader count criteria](ReaderSeededQuotas2752.md)

## Approach

Allow fractional answer weights on finitely many keys. Do not assume
a simultaneous choice of an integral table covering the desired copies.
Use the actual minimizing table from ReaderSevenExchange2752 in the proof.

## Estimate

Estimated scope is one generic module and one installed specialization.
The following figures are exact, measured by reading seven_capacity_exact
and SevenAllocation. Use C = 322638096043556469568787138910193975296
and B = 6 (Q − 6) M where M is the installed population size, with
natural subtraction. No compilation time or space figure is claimed.

## Worked argument

Let A consist of the positive nonsignalling copies with weights m.
For the minimum-loss table U write L for loss, H for saved weight and
T for the sum of m over A. Thus L + H = T. For each key k define P(k)
as the sum of the damages of its selected answers. The single-answer
proof gives C G(k,w) ≤ P(k) for every word w. When there is spare
capacity the left side vanishes. For any finite set J of keys,
∑ over J of P(k) ≤ H. Indeed a hit copy with witness (l,x) cannot
be damaged at any other key, nor by removing a different word at l.

Take nonnegative rational weights r(k,w) with ∑ over w of r(k,w)
at most C δ per k in J, where δ is nonnegative. Write a(i) for the
sum of r over incident pairs in these rows. Define D by weighting
each copy i by m(i) max(0,1 − a(i)) and summing over A. A copy with
no edge contributes its whole weight to D.

For each missed copy its weight is at most its contribution to D
plus m(i) a(i). Interchange the finite sums on the latter terms.
This gives L ≤ D + ∑ over k in J and w of r(k,w) G(k,w).
For fixed k multiply by C, apply C G ≤ P, then the row weight
bound. Cancel C > 0 to get at most δ P(k). Sum over J to conclude
L ≤ D + δ H, equivalently (1 + δ) L ≤ D + δ T.
In particular D + δ T ≤ (1 + δ) B suffices. This last test refers
only to the input incidence, weights and fractional rows. It has no
occurrence of the minimizing table. The numerical test remains a gap,
as do the other inputs to the certificate.
