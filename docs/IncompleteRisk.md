# Incomplete ownership risk assessment

**Target.** This note concerns checklist item 2.1.5, the `incomplete` price line, which the 2,753 line and the 2,752 candidate both keep ([CHECKLIST.md](CHECKLIST.md), item 2.1.5). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

The step numbers follow the 16-step IncompleteRowsSound map of the
[ownership argument](archive/Uniform2754ChainRimPostLagGapOwnership.md).
Rank 1 needs the earliest review. Confidence concerns the stated paper
claim, conditional on the ticket law. Lean cost estimates the work to
derive it from existing results. Medium means a focused set of lemmas,
large means a new comparison or several connected modules, and very large
means a new construction crossing several existing representations.

| Risk rank | Step | Confidence | Lean cost | Main reason |
|---|---|---|---|---|
| 1 | 9. Projection and path | Low for bare cap, high for corrected arithmetic | Large | The capped phase alone lacks pointwise domination. The corrected budget survives. |
| 2 | 1. Stopped histories | Medium | Very large | Need a cover by positive terms preserving same-word rank correlations, real owners and later free bits. |
| 3 | 10. Restoration and anchor | Medium | Very large | Absolute origin must disappear from all later relative tests of a returning anchor. |
| 4 | 15. Return transport | Medium | Very large | A late repair can overlap the next word in calendar time. Verify exclusion before contracting slots. |
| 5 | 14. Extension policies | Medium | Very large | Good/bad partition, silent inner bit, conflict deductions and later-count choice must hold simultaneously. |
| 6 | 2. Stopped injections | Medium for the coupling, high for the arithmetic | Large | The single compulsory exception is plausible. Avoid conditioning on earlier optional contacts. |
| 7 | 6. Secondary reuse | Medium-high | Large | Sort by the last unrolled interval and keep the true moment inequality before rounding. |
| 8 | 13. Guard freshness | Medium-high | Large | Rule out contributor overlap at 44 and 45, then account for both ordering divisors. |
| 9 | 7. Tilt | Medium-high | Large | Each reused label removes one fresh factor. Repeats require the last stop only. |
| 10 | 12. End words | Medium-high | Very large | Joint law of survivors, activations, failure masks and disjoint outer repairs. |
| 11 | 4. Edge aliases | High | Large | Narrow geometric exception with explicit return fee and orientation checks. |
| 12 | 8. Target probes | High for first-overlap replacement | Large | Low-load window arithmetic passes. A physical probe composition is still needed. |
| 13 | 11. Mark interpolation | High | Large | Positive subset expansion and Hölder, with two different interpolation grids. |
| 14 | 5. Secondary selection | High | Medium | Injectivity is available. Grid rescaling and marked enumeration remain. |
| 15 | 3. Primary geometry | High | Medium | Widest-gap selection and asymmetric trails already exist. |
| 16 | 16. Assembly | High given component bounds | Medium for composition, very large for table evaluation | Nonnegative sums and a shared row factor suffice. Tables remain separate. |

## Projection diagnostic

Run `python3 -B tools/incomplete_projection.py`. Pass `--phase FILE` to check
a GapPhase CSV export. The script uses the public PH denominators and
reconstructs the first-overlap window bound. Every rejected cardinality
is checked with an exit upper bound as in `OrbitFirstScreen.stepQuote`.
Use `--books` to regenerate [IncompleteBooks](../src/Uniform2754IncompleteBooks.lean).
Its theorem `checked` supplies a `Cyclic.Book` for every load 4…28, using
4,727 interval checks over 1,100 load-date pairs. This checks the first
overlap counts only. The numerical diagnostic for every allowed cut b takes the minimum over r from t through b−1
of reach(t,r) times 2049 / 2^min(11,b−r). The r=t term alone limits this
to 2049/2048. Of 2,500 eligible triples, 190 have a projection above one.
All 190 have stored phase one. This does not prove the physical mass exceeds
the cap. It shows where the proposed upper bound does not imply that cap.

The upward-rounded maximum ratio to the stored phase, floored at one,
matches all 2,025 exported phase fields. This covers any route choices.
Using the exact charged row times the larger of the fixed and phase factors,
the tilt factor, and the indicated prefix scale gives the following ceilings
in raw μG, conditional on the archived inputs.

| Prefix | Total |
|---|---:|
| Directed per cell | 353.802830 |
| Uniform 11/8 | 481.765823 |
| Uniform 3/2 | 525.562716 |

Use the corrected projection directly or carry the already budgeted
comparison factor once. The 3/2 scale from the earlier endpoint-only
comparison no longer fits. The fixed, tilt and prefix columns were inputs
to this check. No fresh evaluation of the suffix tables was performed.

## Stopped-injection diagnostic

Run `python3 -B tools/incomplete_stops.py`. The test enumerates 14,553
short windows for t=2…28 with 2,743 intersections. All 27 fee exceptions
are at release t, displacement +1, generation nine, costing four units
instead of two. For either orientation of the previous sibling, at most
one of its two selected immediate witnesses can land at that exceptional
site. A center departing at the miss would visit the unvisited sibling.
This agrees with `HighSource.ageFees`. The field `Incoming.unique` in
`Uniform2754HighSourceHistory` explicitly **requires** uniqueness.

The second test compares the descending recurrence with independently
choosing then ordering subsets for 3,000 profiles over q=4…28, covering
up to three rates of eight, one of four, and any split of twos and ones.
All 58,400 degree extensions pass in exact integer units. Relevant Lean
results include `subsetStep`, `orderedUnion`, `priceAssigned` and
`scaleProd`. There is no test of the extension inequality on rounded
upper moments, which need not satisfy it.

The next witness to construct is one stopped summand satisfying
`Incoming.unique` and `Incoming.stable` after removing optional silent
contacts. Prove the summands cover every actual prefix and preserve
its rank-word law before applying the numerical rate test. In parallel
mathematical work, test absolute-origin independence of the restored
anchor with a later return. These are the remaining high-risk couplings.
