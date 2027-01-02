# R.13.8.1.u8 — missed mass at one answer

[Reader count criteria](ReaderSeededQuotas2752.md)

## Approach

Use optimality of the installed answer table to compare the weight
of misses that one answer could recover with the actual cost of
removing each individual selected answer. This counts only copies
which would lose their last witness.

## Estimate

Estimated scope is a finite lemma module and its installed specialization.
The exact row capacity, measured by substituting row 7 of physicalCap in
Uniform2752ReaderIncidence into FitsRow, is
2^71 floor((2^64 + 134)/135) = 322638096043556469568787138910193975296.
The integer value was measured by evaluating ((2**64+134)//135)*2**71
in Python. Build costs are unmeasured.

## Worked argument

Work on the active copies A, with nonnegative launch weights m.
Write U for a minimizing feasible table. For a key k and word w,
let G be the sum of weights of missed copies having edge (k,w).
For a selected v at k let D(v) be the weight of copies hit by U
which are missed after removing (k,v).

Replace v at k by w. The selected count cannot increase even when
w was already selected or equals v. A previously missed copy incident
to (k,w) is covered, and any lost copy contributes to D(v).
Thus new loss plus G is at most old loss plus D(v). Minimality gives
G ≤ D(v). For each hit copy fix any witnessing pair. Only deletion
of this pair can cause a miss, so the D(v) contributions are disjoint.
Summing gives the selected count times G at most the total hit weight.

If the key has space for another word, inserting w alone shows G = 0.
Otherwise integrality of the row capacity and feasibility give equality
between the selected count and the capacity. Thus in both cases capacity
times G is bounded by the hit weight. This also covers an empty table.

For the installed specialization, active means positive multiplicity
and no terminal signal. All other copies cost zero for every table,
so count_at_eq and seven_active_hit_iff transport optimality exactly.
No independent sampling or regularity is needed. The resulting inequality
controls a single key and word. Summing over possible missed clauses
within the global allowance, including empty clauses, remains a gap.
