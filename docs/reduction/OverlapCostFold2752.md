# Recover every overlap cost word

For Uniform2754OutsideStoredOverlapUnits at 315d20a4c keep
indexRow, reprRow, nReps and billRow, including reusedWord0.
Replace only the body of costRow. Retain all original tests
and theorem statements.

## Construction and invariant

Build b from 61 down through zero. On entry, for every larger
date below 62 the vector holds the packed row for that date.
Use the existing fee expression on this vector, returning scale
when b′+3m≥62 before looking up b′. For i<nReps b, write
p=rep b i. For m<21 put scale in inactive positions b+3m≥62.
For active positions compute

    P = ceil(26 · sum [fee m (wholeJump e) (b+1)
                       for e in wholeRelevant b if wholeEligible p e] / 2047)
    V = max ({P} ∪ {fee (m-d) (b+3d) p | d ∈ {1,2,4,6,12}, d≤m})
    X = min scale V

All reads use larger dates by WholeHits or d>0. The construction
extends the invariant by one row without any same-row dependency.
Since 0≤X≤scale=2^48, summing X shifted by 49·(21i+m) gives
the exact packed fields with no carry. Outside the 62 dates
return zero as before.

For every active field, if X is scale then the scale disjunct
of test holds. Otherwise X=V, so all five applicable continuation
bounds follow from the maximum, and the payment bound from
2047 P ≥ 26 times the sum. Inactive fields pass by the date
guard. This proves the construction meets test. Use the existing
kernel checks also for start, endCost, mono, advance and lookup.
There is no need to infer start from test, which alone allows
larger costs.

## Replay and trade

Run `python3 -I -B docs/reduction/scripts/OverlapCostFold2752.py`.
The reconstruction matches all 62 packed words including 4593 active
fields and 4983 inactive fields. Output SHA256
`699b47dc933b3b671694925ffb7c9cf460fdaf2b224196a5c22099a3165256fc`.

The body is 63899 B out of 73206 B on S. Reserve 12000 B for
the replacement. Neutral 0 μG, −51899 B, +16 s, medium proof
risk. No S1–11 overlap. Subtracting even 15% of the entire module
for SourceStructure row 9 leaves 40918 B additional. Budget two
passes at 20 μs per operation for 62·1033 relevance tests,
62·8·64 eligibility tests, 174463 child reads, 4593·5 continuation
reads and 9576 field writes, rounded up with margin. This assumes
shared vectors computed once and indexed reads. Rechecking the
builder many times during reduction could be much slower. Measure
before adoption.
