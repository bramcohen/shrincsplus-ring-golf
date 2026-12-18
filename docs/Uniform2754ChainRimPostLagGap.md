# Incomplete branch of the low-load direct comparison

All amounts here are raw μG before any global scaling. **Use 353.802830 for a directed per-row comparison with the simpler D1 phase bound, or 481.765823 with uniform prefix reserve.** The [physical comparison](Uniform2754ChainRimPostLagGapOwnership.md) establishes how to use the D1 prefix and the later kernels on paper. Both amounts inherit the independent ticket law, D1 prefix release analysis and directed arithmetic inputs. The two numbers are alternatives. Add it once to the low-load complete prices. If the triple rows are kept on another route, add the complete residual prices only. Remove the whole old interior residual, including any older correction to that residual. No part of the old selector bill belongs in this comparison.

## Which events must be covered

* [actualSplit](../src/Uniform2754OutsideTripleResidual.lean) identifies the actual size-three event plus totalResidual. This version permits any valid upper bound on the occurrence itself, including one smaller than the expected number of ordered witnesses. The [Lag.Valid](../src/Uniform2754ChainRimPostLagLoad.lean) interface instead requests the ordered witness sum itself. Use actualSplit for cells priced by a cheaper direct occurrence bound, and fixedThree on cells still using the ordered charge.
* [restSplit and residualSplit](../src/Uniform2754OutsideTripleResidualSplit.lean) separate minor, long, gapAt and outsideEdge. Interior j is zero-based 1…27, or first failure t=2…28. The low loads in this table are q=4…28, orientations 16,32,64. [interiorTiny](../src/Uniform2754OutsideTripleInteriorCell.lean) eliminates q≤3 for the whole rest event. For a change to the entire size-three route also account for q=3 on that route via the existing inactivity proof.
* [minorWitness](../src/Uniform2754OutsideTripleResidualSplit.lean) gives a complete size 4…min(q,9). [longWitness](../src/Uniform2754OrdinarySplit.lean) gives size 10…q+2 for q≥10. Thus the final complete bucket has to include **all sizes above ten**, including repeats. The sum over candidate sizes is an upper union. Sizes may have multiple witnesses.
* [splitDeep](../src/Alias29ContactsDeepSplit.lean) defines gapAt by failure of full coverage at depth eleven. Its old CSV index m=1 is a code for the whole incomplete event. It does not denote a single marker. The size ≥4 fact for sparse projected probes in InteriorFour does not imply a full cover at depth eleven. A bound based only on complete classes misses this event.
* Keep j=0 and 32…43 on outsideEdge, and j=28…31 on the retained route. The unrevised ResidualProject t=2…26 scope needs two further complete dates t=27,28. Both dates are already included here for gapAt.

## Why the separate comparison works

The D1 branch [gapPrice](../src/Uniform2754HighSourceOrbitFirstPricing.lean) pays the sum of 63 gap lengths plus a long-gap tail. [GapLoadLedger](../src/Uniform2754ChainRepairGapLoadLedger.lean) adds these to fullPrice, which contains the complete classes plus the long-gap allowance. These particular theorems assume n≥29 and j<26. For small loads use [gapControl](../src/Uniform2754OrdinaryGap.lean). It supplies a split at the leftmost longest gap, its length bound, a common frame and the second cover at any admissible depth. The 850 values of gapLimit for q=4…28 and site=12…45 agree with deep_shapes.gap. The maximum is 36. The ≥64 term vanishes, so the large-load long-gap allowance is unnecessary. The two sides of the first cover must still be priced jointly with the second cover.

Use the [directed low-load comparison](Alias29IncompleteRound.md) for each such event. The physical steps required are grouped below.

1. Retain the two side trails and only necessary first uses in the gap. Apply the [ownership argument](pack_join_gapcheck.md) and [incomplete cover argument](pack_gap_proof.md) before dropping negative constraints. Repeated boundary labels and the exceptional previous immediate repair are charged in the old row. The old row includes its factor two.
2. At L≤8 either use an explicit second forest at the allowed depth or the positive area tilt. Longer gaps use the tilt. The first forest budget uses ordered prefix moments A[h]. For a fixed degree k of second-forest requests, the bound has positive linear combinations of A[h] and maxima of A[h]/p^(h−k). The tilt uses maxima of A[h]/p^h. Take the shifted-degree comparison on the true rate vector, where each unused label has rate at least 1/2048. Then substitute upper bounds for A. All expressions in A are nondecreasing and positively homogeneous of degree one. The same properties hold after summing and taking minima of complete alternatives. Hence a simultaneous factor C on all prefix degrees in one (q,width,t) costs at most C on that row, once. Taking a different factor per degree after the maxima would not justify the same rule.
3. Conditional on the helper paths, project the target endpoint before releasing the helper data. Use the archived suffix contracts at cuts 28,32,36,40,44 and the fixed path comparison. For marked products the single averaged target coordinate must be selected from labels and times alone. No conditional redrawing of an occupied path is allowed. See [the marked comparison](forced_age.md). As a normalization reserve, replace the unit endpoint cap by 2049/2048 wherever the uniform upper point mass is 1/2048. A single factor 2049/2048 on the entire row covers this since each option uses only one projection.

## Reproducible numerical check

From trade2755, with the D1 prefix cache and inputs in the second directory, use

```sh
D=$(mktemp -d)
python3 -B Uniform2754ChainRimPostLagGapFull.py "$D" /tmp/high_extend/norm 3
python3 -B pack_join_incomp_marks.py "$D"
python3 -B Uniform2754ChainRimPostLagGapAudit.py "$D"
python3 -B Uniform2754ChainRimPostLagGapScale.py "$D/check.csv" "$D/moments"
python3 -B Uniform2754ChainRimPostLagGapPhase.py "$D/check.csv" "$D/phase.csv"
```

[GapFull.py](Uniform2754ChainRimPostLagGapFull.py) checks the two cache hashes against alias29_high_inputs.log. It reuses the full and short signed kernel ceilings 1+2⁻¹⁷ and 1+2⁻²⁶ from [the upstream arithmetic](Alias29HighUpstream.md), as applied in [the D1 source argument](Alias29HighSource.md). All later nonnegative arithmetic runs with strict upward binary64 rounding. The only subtractions on floating inputs are exact complements of reciprocal powers of two. The replay emits hexadecimal floats, converts them to exact fractions, checks floating exceptions and requires zero skipped mass on all 75 runs. It stops after the short kernel at the seventh word because no later word contributes. With q≤28 every eligible subset fits the kernel degree limit.

Use z' = min(y,q−k−x−r) after r arrivals. At most y previously released labels and at most q−k−x−r unassigned slots remain. The new state therefore has nonnegative counts. A padded slot replaces a dormant label with one charged at 1/2048, leaving the number eligible in both halves unchanged. The first padding can occur in word index three. At this and all later words used here the dormant rate p ≤ 1/2048. The sum of available rates increases by 1/2048−p per pad. The possible tagged premium can only increase, and the recent count used in the prescribed-rate polynomial is saturated at q. Thus under the D1 release assumptions the padded state is an upper on each physical state. No mass is pruned.

[GapAudit.py](Uniform2754ChainRimPostLagGapAudit.py) repeats the geometry checks including 22,671 release cases. It verifies the lower generation cutoff before width·2^(t+j) reaches 2048. Reflecting the whole initial support about its midpoint changes a left turn to a right turn, so only the odd final positions need testing. The audit also checks 8,668 restored marker and averaged-anchor inequalities including t=27,28 and 59,972 unmarked coefficients of the second forest. Giving the audit two further arguments, "$D/moments" and the old ResidualMoment output, compares all 34,425 coefficients. Ratios to the old control at /tmp/primaryLower/moments ranged from 0.9999122623 to 1.0000457922 rounded outward. That control had an age count capped at 28 instead of q, pruning and nearest rounding. The new results require none of those three choices.

[GapScale.py](Uniform2754ChainRimPostLagGapScale.py) compares rational inputs exactly. For each of the 2,025 rows let Aold[h] be the archived stage_moments input with its [directed allowance](Alias29PrefixBound.md), divided by old(width,q). Anew[h] is the D1 output times the maximum initial release factor through slot 45 raised to h. Each row uses the largest ratio Anew[h]/Aold[h] over 0…q. The maximum over all rows is 1.246298514 rounded up, at q=28, width 64, t=25 and degree zero.

[GapScale.csv](Uniform2754ChainRimPostLagGapScale.csv) reports alternative estimates. Columns are not additive.

| Assumption | Total μG |
|---|---:|
| Historical directed row | 281.366118 |
| Measured ratio, floored at 1 | 284.279655 |
| Round ratio upward to 1/64 and add another 1/64 | 291.980498 |
| Same with endpoint reserve | 292.123066 |
| Uniform factor 3/2 with endpoint reserve | 422.255255 |

For the last line one sufficient condition is that actual upper moments in every row and degree are at most 3/2 times Aold. This leaves over 20% multiplicative room on the measured maximum ratio. The historical fee is numerator divided by 2^bits from pack_join_incomp.csv times weight/old exactly once.

## Physical inputs and proof status

[GapOwnership.md](Uniform2754ChainRimPostLagGapOwnership.md) maps the real helper assignments to the two forests and the five possible cuts. The earlier release law and independent ticket assumptions are those of D1. No new surcharge arises from the physical identification. Run `python3 -B Uniform2754ChainRimPostLagGapSuffix.py` for the additional guard, grouped-return and timing checks.

The original directed inputs, updated recurrence, witness enumeration, ownership and numerical comparisons still require formal certificates. The final theorem must consume these via restSplit or actualSplit. There is no outstanding prefix pruning charge on this route.

## Simpler projection alternative

[GapPhase.py](Uniform2754ChainRimPostLagGapPhase.py) prices the cost of using only the D1 first-overlap refinement, removing the older phase comparison with one free endpoint. It checks the base cap integers on the small counts and finds witnesses for 4,727 inequalities used by the D1 first-overlap calculation. [witnessed](../src/Uniform2754HighSourceOrbitFirstScreen.lean) and [spanFirst](../src/Uniform2754HighSourceOrbitFirstWindow.lean) are parametric in q. Their existing large-load witness tables must be extended to these 25 values of q. Use the cap words from OrdinaryGapLimits for 4…27 and Alias29WaveNumbers for 28.

* At each retained probe at r with h fresh target bits use at most (q+window(q,r,2^h))/2^h, capped at one, for h=1…11. A passing site is visited or reconstructed, and h≤11 gives a consecutive interval with no wrap multiplicity. Optimize the sequence by scalar recurrence. At a projected cut B allow any final probe r from t to B−1. Multiply its cost by 2049/2^min(11,B−r) and minimize. This includes the endpoint adjustment.
* In the fixed path alternative recompute the prior probe recurrence with the same window function. Retain its guard and one rank check per fresh word. Use the larger of the fixed and projected price ratios, also allowing 1. This ratio bounds the increase under any previous choice of alternative.
* For a gap length L, at depth h=min(35−t,10−ceil(log₂ L)), changing the area limit by ΔV costs at most exp(5 ΔV/2^h). Maximize the positive increase over every legal length and use (1−5 ΔV/(1024·2^h))^(−1024) as the upper. This factor also overpays explicit second forests, which use the unchanged gapLimit. All three comparison ratios are rounded upward to multiples of 2⁻³².
* None of the old optimization choices needs to be reconstructed to justify this inequality. Each valid historical alternative has a replacement with the stated multiplicative loss. Proving raw direct bounds from scratch in Lean will still require an executable choice and certificate per class.

Run `python3 -B Uniform2754ChainRimPostLagGapPhase.py Uniform2754ChainRimPostLagGapScale.csv Uniform2754ChainRimPostLagGapPhase.csv`. The [result](Uniform2754ChainRimPostLagGapPhase.csv) has separate totals for alternate prefix assumptions. These **replace** all numbers in the earlier table.

| Prefix ceiling | Total μG rounded up |
|---|---:|
| Directed ratio floored at one then rounded upward to the 2⁻³² grid | 353.802830 |
| Per-row 1/64 grid with one reserve tick | 363.381590 |
| Uniform 4/3 | 467.166859 |
| Uniform 11/8 | 481.765823 |
| Uniform 3/2 | 525.562716 |

The 11/8 ceiling leaves just over 10% between observed and allowed prefix ratios at the tightest row. The remaining hypotheses on the prefix, secondary assignments, late cuts and numeric checks still apply.
