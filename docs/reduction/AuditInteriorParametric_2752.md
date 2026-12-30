# Audit of InteriorParametric2752.md (worker 22)

Sources only. Note and Lean read at the tip c90e0f6e29 of bramcohen/astra-w22-interior: Uniform2752InteriorParamCredit, ParamPrefix, ParamAmount, ParamSlice, ParamTrace, and the reused Uniform2752InteriorHistory Replay, Match, Trace, Certificate and Uniform2752InteriorBandLabels for the definitions they use. No Lean build was run. No sorry, axiom, admit or native_decide text in the five Param modules or the History modules read.

## 0. Verdict

The five Param modules state and prove what the note says, and the proofs I read are complete terms. The result is conditional exactly as the note says: stepE takes RowsAt as a hypothesis, and nothing on the branch outside the Param modules constructs RowsAt, TokenRows, TokenSlice, Geometry or Local (searched all of src at the tip; the ten textual hits are unrelated declarations sharing a short name: AllRowsRunAt, TPrefix.toPrefix and its uses, descendSlice_toPrefix, and an envelope_step in Uniform2754LatePrefixRationalForward). So this is a proved reduction of Step E to per-trace row data, with zero numerical content of its own. The 6,023,742 ticks is not touched by these modules. Allowance, not a proved bound.

## 1. One formula per extendible prefix (ParamCredit)

- credit last R a l is the sum over x in R of a x when last l = some x (13). MATCHES e(l).
- credit_sum (30): the sum over labels of credit (latest S rank y f) R a is at most the sum of a over R, for any finset R with a nonnegative on R. Proof read: sum_comm, then for each x either one label claims it (latest_unique gives uniqueness) or none does. MATCHES "two different labels cannot claim x", "interchange the sums" and "remains true for a partial set".
- envelope (43): ((if l ∈ E then 0 else L / card Λ) + credit) / 2048. MATCHES w(l) with q = card Λ.
- envelope_step (47): from d ≤ E.card, card Λ ≤ L and the allowance sum ≤ A, the envelope is nonnegative and satisfies StepBound with budget (max (L − d) 0 + A) / 2048. Proof read: it takes the third disjunct of StepBound, which is Scaled (InteriorBandLabels 17), with B = 2048. MATCHES.

## 2. Prefix from Local and Geometry (ParamPrefix)

- Local (14) has fields L, A, d, E, R, a, enough, live, bill : max (L − d) 0 + A = b y, pos, allow, avoid, transition. transition is per completion z agreeing with f: either base ≤ (L/q)/2048, or some x in R is the latest record of the completed label and base ≤ (L/q + a x)/2048. MATCHES "its own latest exit credit" and "one completion at a time". avoid says a completed label is never in E. MATCHES "an excluded label has no live completion".
- localBudget (33), proof read: uses latest_agrees to move the record test from the completion to f. MATCHES "the replay equality for latest transports this single-record test to f". It needs M.B = 2048 and that y is free.
- Geometry (50): den, rank, inj, last, site. site is asked only for y free and f with an agreeing extension. MATCHES "Local is requested only at an extendible nonhead" and "impossible sites admit no extension, so no budget there".
- toPrefix (61) builds Histories.Prefix (HistoryMatch 102); its nonhead field is exactly the Budget existence. MATCHES.

## 3. Amount, Slice, Trace

- liveRate (ParamAmount 16): for 2 ≤ u and 1024 < u·2^s, q ≤ value (basic u q s). MATCHES "take L from basic only at a live date" and "strict support". Note the extra hypothesis 2 ≤ u.
- toAssignment (21) and paid (41): from Geometry and the per-site hit bound, D.mass p ≤ cap whenever M.total I b ≤ cap. MATCHES.
- TokenSlice.ofRecords (ParamSlice 17) quantifies its own types ι ρ Ω Λ inside the constructor. MATCHES "each active draw with its own history type". bound (30) is slice_bound (HistoryCertificate 150) after paid. TokenRows.toSlices (51) copies fields and replaces records by bound.
- mandatoryRow, ordinaryRow, emptyRow (ParamTrace 13, 23, 30) match the two Arrival laws as described: the factor is outside in mandatoryRow, ordinaryRow isolates rank 0 with divisor 2·2048·(m+1), emptyRow is an equality. No theorem connects them to TokenRows.localBound. The note says "available to establish", which is accurate.
- RowsAt (57) quantifies only over supported traces; allTraces (62) uses inactive for the others; stepE (72) is marked_payment applied to allTraces. No case split on State. MATCHES.
- State is Fin 13 × Fin 8 × Fin 29 × Bool and state_size proves 6032 (HistoryTrace 20, 22). 13·8·29·2 = 6032. MATCHES.

## 4. Numbers

- 6,023,742 appears in InteriorHistory2752.md 491 and InteriorHistoryReview2752.md 160 on the same tree. It does not appear in any Interior Lean file. The note says it is "conditional on the same pair ceilings" and "no new numerical cap follows"; consistent.
- (16,4,6): 16·2^4 = 256, not above 1024, so if the triple is (u, s, q) it is outside the live condition of liveRate. The triple appears nowhere else in docs/reduction, so I could not confirm the reading of its coordinates. NOT LOCATED elsewhere.
- The time estimate is stated as unmeasured.

## Not checked

- Lean build, axiom report, time and memory.
- Proof bodies of toAssignment, paid, the three row lemmas, and of the seven History modules.
- InteriorHistory2752.md and its review, including the derivation of 6,023,742.
- Whether Local and Geometry can be met by the physical histories; that is the open content.
