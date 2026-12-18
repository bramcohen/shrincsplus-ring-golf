# Lag 15 replay and risk assessment

The companion [Lean guide](Uniform2754ChainRimPost.md) describes the proved interfaces. The numbers here are numerical forecasts. A negative delta releases room. A positive one spends room. Each row compares the same load with the same prefix baseline, in μG. No row is credited as a Lean result.

## Reading the two tables

[Combined](Uniform2754ChainRimPostLagCombined.csv) contains one row per load with complete inputs. Sum columns vertically. The full reference for loads 4–28 is 1965.80442278. For a partial run the sum of the reference column tells how much has actually been measured. There is no interpolation across loads.

* `stress_delta` uses the high tariff at every post test. This is a change from the reference, including the switch to minimal selection at all ages and skipping 43.
* `after_post_*` adds a lower late price on histories with no middle misses and replaces the price when precisely one post test was missed on that support. The prefix for this correction retains its grants and omits its base. At early post times the replacement uses the actual site, counts and binary activation.
* `both_*` also replaces eligible isolated middle misses on histories with no post misses. This is the column to compare with available room. The other columns are alternative scenarios. Adding them would count the same events repeatedly.
* `waived_tail` pays 1024 in units of 1/1024 for a sole post test at t=29…35 when selected count m>2 or K exceeds the quoted range through 6. `extrapolated_tail` repeats the last available row instead. Both columns retain the same assumptions elsewhere.

[Buckets](Uniform2754ChainRimPostLagBuckets.csv) is diagnostic. Positive saving here means cheaper. `Kmax` is cumulative. Scope `both` includes middle sites 10…28 and terminal sites 29…35. Each displayed min/max optimizes separately. These cannot be added to the combined table.

## Arithmetic and disjointness

Within a cell use A−D+E, subtract credits in that same cell, then take the maximum over the orientations of the interior term. This order matters. The old and new books are maximized separately. The ordinary component is simply added.

K counts arrivals booked at t+10 through min(t+15,43). K is zero at t≥34. The early post comparison stratifies K through min(q,10) and pays 1024 beyond. Among those arrivals, count those at the first two positions. Group the latter as 0, 1, 2 or more. The first two bins use a zero probe and the secant at 1/256. For nonnegative coefficients and total mass M, zero mass Z, and secant S, the mass at exactly one lies between max(0,(256 S−(M−Z))/255) and S. Choose the endpoint giving the higher price. Use the more expensive price over the splits of the first two positions within each bin, separately for each activation.

Middle replacements apply to f=2…9, t=j+f in 10…35, K=0…2, and additionally m≤2 for t≥29. Other middle slots retain the old quote. For the original valuation, probes at 0 and ±1/256 isolate the constant and bound the odd and even contributions. The normalized first and second coefficients each lose at most (full−zero)/65536 to higher terms under coefficient nonnegativity. Subtract this allowance before taking credit.

The site spectra are floating diagnostics from 17 signed nodes and an extra evaluation at 1/2. Signed probes bypass clipping negative tensor entries. These are projections when the degree exceeds 16. A small residual on the check point is useful evidence, not a coefficient bound. Use only the unweighted probe file ending in `-1.json` for the old isolated post price. Earlier scalar probes with other multipliers used a different tilt. The actual K probes now use the explicit site window in LagJoint and LagSites. Do not add pair, rolling, first-only or mixed exploratory credits to these totals.

## What remains to close

1. The early high fallback uses 2.8 times the K=2 base and 1.4 times its increment, rounded up to sixty-fourths. Its early formula is reused through t=35 even where the sole-miss replacement uses terminal data. The lag allowance charges 1.20 at lag 11 and 1.10 at the other lags 10…15. These are assumptions on remaining histories. A finite lag alone does not prove that the multipliers cover them.
2. Separate mixed histories with a single post test from histories with multiple post tests. For the former use the actual scheduled middle debt, including which depths intersect the mark. For the latter split by the ordered gaps and by the number of arrivals, retain selected terminal counts, and pay full price for unsupported combinations. Where this is too expensive a measured conditional continuation is needed. A total cost measured at the assumed price does not bound losses if that price fails.
3. Replace sampled suffixes in FirstTwo, Tail and the middle tables with uniform coverage or verified upper envelopes. Retain the original tables alongside any sharper candidate during cross-checking. The adaptive Pilot itself checks the full suffix.
4. Replace floating coefficient extraction by nonnegative finite recurrences or rigorous bounds on truncated tails and arithmetic. Check physical-to-table incidence before claiming the credits. The Lean one-degree and activation lemmas in the companion guide cover individual steps only.

## Reproduction

Run from trade2755. Use the shared libraries of the prefix replay and the [rolling screen instructions](Uniform2754ChainCompactWindowRolling.md). Generate the prefix reference books and the Pilot, FirstTwoStudy, Tail, MiddleSoloStudy and MiddleTailStudy directories with matching inputs. For the original higher-resolution FirstTwo anchors run FirstTwo.py for q=16,20,24 before AllScreens group. The middle command with bucket 64 takes priority when all 912 rows are present. Each changed model needs a fresh replay directory.

```sh
export WINDOW_EXACT_LIB=/tmp/Uniform2754ChainCompactWindowExact4.so WINDOW_TENSOR_LIB=/tmp/Uniform2754ChainCompactWindowTensor2.so OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 WINDOW_REPEAT_MARKERS=1 WINDOW_REPEAT_ORDINARY=1 WINDOW_DRAW_LIB=/tmp/Uniform2754ChainCompactWindowDraw.so;
nice -n 12 python3 -B Uniform2754ChainRimPostLagReplay.py /tmp --loads {4..28} --workers 2
python3 -B Uniform2754ChainRimPostLagCollect.py /tmp
```

Replay accepts disjoint queues with `--parts high` or `--parts base credit sites` and skips existing outputs. Allow substantial memory for simultaneous high loads. Collect checks file counts, caches complete per-load summaries by input digest, and rewrites the CSVs from complete rows only. It prints the fraction of the reference represented. For mixed sensitivity, in the same environment run

```sh
P=Uniform2754ChainRimPostLag
python3 -B "$P.py" /tmp/chainbinsLag15 --workers 2 --loads 20 --parts noneA noneD noneE weakA weakD weakE
python3 -B "${P}Mixed.py" /tmp/chainbinsLag15 20 /tmp/Uniform2754ChainCompactWindowPrefixStudy
```

This scales post tariffs by 0 and 1/16 and removes the no-middle branch at matching scale, including the prefix base. The degree-one lower and upper values assume the remaining polynomial has nonnegative coefficients.


The [input manifest](Uniform2754ChainRimPostLagInputs.csv) records the exact middle suffix menu used at each load. The checksum includes the generated post tariff and each consumed TSV by filename and content in inventory order.

## Dense cluster diagnostic

Run `python3 -B Uniform2754ChainRimPostLagDegree.py /tmp/chainbinsLag15 20 mid early` with the same environment. This script scales post bases and increments by x. The unscaled prefix base is 2. Every missed slot costs at least one power of x. Several grants at the same slot can add powers. A tail bound on degree therefore bounds the paid mass of at least that many misses.

Evaluate the no-middle excess at x=1 and subtract the degree h−1 extrapolant through 0, 1/16, …, (h−1)/16 evaluated at 1. For a monomial of degree d<h, the remainder vanishes. For d≥h, it is the product of the h node differences from 1 times the complete homogeneous polynomial of order d−h on the nodes and 1. The term involving only 1 gives a lower bound of 1 on this last polynomial, and summing all geometric series gives an upper bound equal to the reciprocal product of the node differences. Thus dividing the remainder by the product gives an upper bound for each corresponding nonnegative coefficient tail. The reported lower endpoint concerns degree and need not lower-bound the number of distinct misses.

At q=20 the active-late upper estimates on the high tariff were 0.11434 μG for four or more misses, 0.00854 for five or more and 0.000482 for six or more. Restricting all misses to t≤35 gives 0.03488 μG at four or more. These are current paid masses under the assumed prices. Changing those prices also changes the tail.

The same script also evaluates the excess at x=2. Normalize the polynomial by replacing x with 2x and halve the probe locations for the normalized extrapolation. This gives a direct warning about sensitivity to a possible twofold fallback. Under doubled base and grant at every post slot, the corresponding four-or-more estimates are 1.981 μG including all post times or 0.590 if confined through 35. For five or more they become 0.290 and 0.0611 respectively. These conditional estimates do not prove that doubling suffices.

If three missed tests can keep their ordinary price on every history with four or more misses, and every remaining base and increment grows at most r-fold, then each degree d contribution grows at most by r^(d−3). This follows by reserving at least one unchanged factor on each of the three guaranteed tests. Divide the scaled fourth-degree tail estimate by r³ in this case. At q=20 the resulting ceilings for the no-middle portion are 0.248, 0.586 and 1.699 μG for r=2,4,8. Run `POST_DEGREE_SCALES='2 4 8' python3 -B Uniform2754ChainRimPostLagDegree.py /tmp/chainbinsLag15 20 mid`. The key unpaid condition is that three tests keep their ordinary quotes even after incorporating later markers.

A graduated allowance is cheaper. Order the factors on a history of m misses from smallest to largest, each factor bounding inflation of both its base and increment. Suppose the i-th order statistic is bounded by rᵢ with r₁ ≤ r₂ ≤ … and eventually constant. A term of degree d≥m uses at least one factor from every miss. Bounding the remaining d−m factors by rₘ gives at most the product of the first d entries. Bound each degree below the plateau by the upper estimate for that degree or higher minus the lower estimate for the next tail, at matching orientation. For the rest, evaluate the last tail scaled by the plateau and apply the common prefactor. For q=20 with no middle misses, r=(1,1,1,2,4,8,8,…) gives an estimated additional charge of at most 0.213 μG. Include 1 in POST_DEGREE_SCALES alongside 8 to reproduce this case. The ordering hypothesis and numerical validation remain open.

Mixed histories are a separate risk. With at least one middle and one post miss, the high book gives the following estimated costs by load and orientation. Degree one contributes to exactly one post miss. More than one activation on that miss can move part of its cost to higher degree.

| q | All mixed μG | Degree-one contribution μG |
|---:|---:|---:|
| 16 | 11.346–11.529 | 9.377–9.654 |
| 20 | 21.912–22.333 | 17.282–17.909 |
| 24 | 22.639–23.524 | 16.586–17.625 |

These values are already inside the combined books. They are measured under the initial tariff assumptions and must not be added to the combined deltas. The largest part of the exposure is therefore worth testing first with exactly one post miss and arbitrary earlier middle debts.

## One post miss with one or two middle misses

The signed support arrays retain the width, j, post site, orientation and post activation status. With two middle misses the indices f<g fix both endpoints and all interior sites are direct. At each endpoint sum the occupied and unoccupied prices and subtract the forced-direct value. Keep the calendar indexed by g even in subtraction terms. A terminal position with no activation flag has only its unoccupied term. At f>1 the additional special repair at j+1 is excluded from this support and stays in the unclassified remainder. The general replay at q20 mode A f=2 post age 10 gave 0.009320332 before removing the special term and 0.008204880 after, matching the isolated probe within 5e−15.

The binary price on these masses pays the base when inactive and the activated total once if active. This comparison discards extra powers of the grant. It does not give the full old price for a history with repeated activations. The early and terminal K/m scenarios hold the late menu fixed. They are not a weighted average over K or m. For the t≥36 contribution LagLateMenu reconstructs the actual late menu with the same rounding and grouping as the mixed high replay.

Run with the shared library environment above and the affine screens supplied by the rolling study.

```sh
R=/tmp/chainbinsLag15
P=Uniform2754ChainRimPostLag
for mode in A D E; do
  python3 -B "${P}Singleton.py" 20 "$mode" "$R/fullOne${mode}20.npy"
  python3 -B "${P}Double.py" 20 "$mode" "$R/double${mode}20.npy"
done
for mode in A E; do
  python3 -B "${P}LateMenu.py" 20 "$mode" "$R"
done
python3 -B "${P}SubsetCheck.py" 20 A "$R" 2 1
python3 -B "${P}SubsetCheck.py" 20 A "$R" 1 2
python3 -B "${P}Affine.py" /tmp 20 "${P}Affine.csv" 1 2
```

The check scripts expect fresh output paths where files are opened exclusively. The affine tables use the same A ratios for D. All estimates in this section remain separate from the combined totals.

## Right-span check and supported mixed replacements

Use `both_sorted_right` as the current main forecast. It recomputes `both_waived_tail` with the corrected age-10 right spans in the isolated post menu. The older columns remain for comparison. The lag-15 high profile also uses the updated q=4 inputs. Run the rolling study's RightSort step to produce `Uniform2754ChainCompactWindowRightSort` with subdirectories Pilot, FirstTwoStudy and Tail before collecting. LagRight computes the correction by itself. LagAge reports sensitivity in μG per 1/1024 increase in the indicated base or activated total. Both diagnostics are snapshots. The combined table re-evaluates the sorted prices when each load is added.

The [mixed table](Uniform2754ChainRimPostLagMix.csv) reports alternatives to the last column of Combined, using the same reference. Every column after the reference is a delta. A blank means unmeasured. In each scenario only a single missed middle test and one missed post test at t≤35 are repriced. When f>1 the extra j+1 possibility stays at its old charge. The changes apply to the binary portion of the grant, leaving extra multiplicities on their existing tariff.

* `mixed_K0_m0`, `mixed_K1_m0`, and `mixed_K2_then_K1_m1` apply fixed example prices to every eligible event. In the third example, K=2 on t≤28 and K=1, m=1 on t≥29. Always take K=0 at t≥34. These columns give sensitivity.
* `supported_K0` makes the replacement only when the future arrival count really is zero. For t=29…35 it additionally requires m≤1 and uses the larger of the two prices. An exact zero tilt on the actual site window supplies these masses. Unclassified cells keep the previous tariff.
* `supported_K0_K1` also replaces K=1 on that same terminal support using a secant at 1/256. Use the lower mass endpoint for positive savings and the upper endpoint for losses. The total from all terminal counts may be used in the lower endpoint because its contribution is subtracted.
* All three conditional price dimensions still require validation. Supported here refers to the support of a table. It does not certify the prices, the floating probes, or the high fallback.

LagBand evaluates the same transfer backwards once per endpoint interval. The two carry columns keep grants applying on a word boundary. LagMerge reuses the same matrices for three books. D uses the spaced prefix. E also changes the first-column quotes, via reserved indices 240 and 241. At q20 all three books through t=35 matched the previous per-site calculation to within 1.5e−17 per entry. The held K=0 early entries agreed within 4e−18.

```sh
R=/tmp/chainbinsLag15
P=Uniform2754ChainRimPostLag
python3 -B "${P}MergeQueue.py" "$R"
python3 -B "${P}MergeQueue.py" "$R" --keep
python3 -B "${P}MergeQueue.py" "$R" --thin
python3 -B "${P}MixCollect.py" /tmp "${P}Mix.csv"
```

Use the QuickCases and QuickTerminal tables from the rolling study. Each queue skips existing files, assuming unchanged prices. On the unfiltered pass an existing fullOne file can supply the identical data. Use a fresh directory after changing any model input.

For a study of three or more middle misses, run the following for each mode. It bills the entire f…g range with mandatory endpoints and subtracts the two-miss response. The initial study covers t≤35. The displayed late column is zero for this scope because t≥36 is excluded.

```sh
for mode in A D E; do
  python3 -B "${P}Band.py" 20 "$mode" "$R/band${mode}20.npy" band 1,2,3,4,5,6,7 3,4,5,6,7,8,9
done
python3 -B "${P}Affine.py" /tmp 20 "${P}Affine.csv" 1 2 3
```

## Grant audit and prefix alternative

The older probe labels 0 and 1 were described as inactive and active. There is an important distinction inside a four-position word. Let M denote the indicator of a missed test, A the indicator of at least one eligible arrival at the next position, and N the arrival count. The existing Direct polynomial pays

    (1−M) + b M + ((1+g)^N−1)

within a word. At a word boundary its last summand is already multiplied by M. Hence the two probe coordinates are M−A and A inside a word. M−A can be signed. This explains the negative diagnostic on four consecutive post slots. The correct positive basis is M and A, or M and MA at a boundary. For prices b and G on no activation and activation, use coefficients b and max(0,G−b) on that positive basis. A price change must use both grants on the same support. For a pair with prices p00 through p11, the mixed coefficient on A1 A2 is p11−p10−p01+p00. If it is negative, the unrestricted activation formula alone cannot justify the price. Increase p11 or compute actual intersections.

LagSiteReport and the supported columns in LagAffine now apply secants to the two positive measures separately. LagBucketReport also removes the target offset in the middle probes. Those probes leave p=2/1024 in fee slot 0. Thus the sum of the two coordinates is (1−2p)M, while coordinate 1 reads A+pM. Divide the sum by 1−2p and subtract pM from coordinate 1 before applying the price. Other sites in the middle probe still use p, overpricing the desired monomial. All accepted charges remain nonnegative. Intermediate corrections are floating projections.

There is a tighter conditional price available on the prefix. For an ordinary grant at a test whose next arrival is inside the same word, pay

    (1−M) + M (b−1+(1+g)^N) = 1 + M ((b−2)+(1+g)^N).

This reduces the charge by (1−M)((1+g)^N−1), always nonnegative. LagGrant implements the expansion on silence sets. Leave synthetic helpers, mandatory positions and grants crossing a boundary unchanged. LagPrior applies this only in the monomial with all middle and post tests direct, without any synthetic surcharge. This term is distinct in the price expansion even when two terms price the same realized history. It uses the same width, orientation and selected terminal branch as the old evaluation. No other terms change. Check the earlier grant hypothesis before using this as a formal saving.

[Prior](Uniform2754ChainRimPostLagPrior.csv) gives the old and new values of that term separately, then the saving evaluated orientation by orientation. Use savings_inclMin as a lower estimate of the saving even if the orientation maximizing the complete bill changes. The alternative is separate from the combined and mixed forecasts. Subtract it once on the same measured loads.

```sh
P=Uniform2754ChainRimPostLag
R=/tmp/chainbinsLag15
python3 -B "${P}Prior.py" "$R" "${P}Prior.csv" $(seq 4 28)
python3 -B "${P}QuadTail.py" 20 /tmp/chainbinsQuadTail 1,1,1 2,2,2 3,3,3
python3 -B "${P}Silence.py" 20 /tmp/chainbinsSilence 1,1,1 2,2,2 3,3,3
python3 -B "${P}Grant.py" test none /tmp/chainbinsQuadTail
python3 -B "${P}Grant.py" test after /tmp/chainbinsSilence
```

LagSilence independently calculates the price with actual activation on a miss using probes with and without a blocked next-position arrival. For the q20 diagnostic at width 16, j=23 and four consecutive later sites starting at 35, the original transfer had a minimum signed coefficient of −5.73e−12. The recomputed exact-on-miss coefficients are nonnegative and match the separate silence probe within 7e−24. Across the three equal spacings 1, 2, 3 all exact-on-miss coefficients in the q20 sweep are nonnegative to displayed precision.

## Selected mixed histories

CrossReport is a sparse sensitivity study of a single middle test and two post tests. It covers f=1,2,8,9, first post age 10 or 12, and gap 2,4,6. Each w column is an ordinary-only multiplier on one of the four activation prices in units of 1/1024². The signed-basis qualification above applies. The E-only CrossTilt study uses the largest selected rows by ordinary cost. K counts every booked arrival in the union of the two future windows, with repeated arrivals counted. When the second post test is at least 29, add the terminal selected count m once. The slots are disjoint at gap 6. The last row of each group aggregates counts ≥4. The split is an estimate from evaluations at 0, ±1/64 and ±1/32. For positive coefficients the first two reconstructed coefficients are biased down and the third is biased up.

```sh
for mode in A D E; do
  python3 -B "${P}Cross.py" 20 "$R" "$mode" 1,2,8,9 10,12 2,4,6
done
python3 -B "${P}CrossReport.py" "$R" 20 "${P}CrossReport.csv"
python3 -B "${P}CrossTilt.py" 20 "${P}CrossReport.csv" 36 "$R" /tmp/chainbinsTilt20.csv
```

LagBonus isolates the extra j+1 charge in the residual. LagPotential compares alternative envelopes on the same three-or-more-middle subset. LagLong compares longer support on the same sole-test subset. All three are diagnostics and must not be added to the supported substitutions.

## Joined budget and additional single-test tightening

Read [Totals](Uniform2754ChainRimPostLagTotals.csv) for the current forecast. Each row represents the same load throughout. Sum current_delta for the total change against the sum of reference_uG. Lower is better. Check how many rows have arrived before treating a subtotal as an overall result. This is numerical work and all previously stated conditional assumptions still apply.

* both_sorted_delta is the old sorted column from Combined.
* mixed_delta is the increment in the supported mixed scenario relative to that column. Mixed support high preserves the starting value. K0 or K0+1 records which subset has its own prices.
* prior_saving_min is the conservative orientation estimate on the all-direct middle/post monomial.
* solo_saving_min is the additional reduction for selected single-test substitutions, as computed below. A blank leaves the previous cost unchanged.
* unmixed_delta subtracts both savings from both_sorted_delta. current_delta then adds mixed_delta. current_total adds current_delta to the reference for that load. The separate raw tables show alternative diagnostics. Never stack those tables on top of this calculation.

[SoloGrant](Uniform2754ChainRimPostLagSoloGrant.csv) keeps prices fixed. When a positive price applies to the M and A columns, the new masses with exact-on-miss grants are no larger than the previous masses. This holds for every fixed arrival count K. In the grant column the lost events are those with a direct test plus any excess prefix response. In the base column only the excess prefix response is removed. Keep the previous basis for the entire quoted transfer except for these savings. The three measured coefficients K=0…2 come from the zero and ±1/256 probes on the difference. For K=1 and K=2, subtract the old full positive mass divided by 65536 to cover all higher odd and even coefficients. Clamp negative lower estimates to zero. For the first two slots take the least coefficient independently in the base and activation columns across all allowed split classes. No benefit is attributed to K>2 or to an unpriced terminal selection. The middle sites and post sites correspond to disjoint terms with a single positive middle or post price. The exact prefix saving here applies to those terms only and does not duplicate the direct monomial in Prior.

```sh
python3 -B "${P}SoloGrant.py" /tmp "${P}SoloGrant.csv" $(seq 4 28)
python3 -B "${P}Totals.py"
```

For additional tail diagnostics, CrossTilt accepts --moments to evaluate the same generating polynomial at 1.5 and 2. In that mode Kplusm gives the argument. LagMerge accepts --moment to evaluate at 1.5, counting K in the scheduled post window and adding m only at t≥29. LagLargeM evaluates the ordinary mixed transfer restricted to m≥3. None of these diagnostics supplies an extra credit.
