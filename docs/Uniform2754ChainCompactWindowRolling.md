# Rolling vacancy price for a single post-window miss

All names in this note have prefix Uniform2754ChainCompactWindow. This is an isolated early calculation. No new savings belong in the budget. The fixed 2/16 post charges in PrefixCollect are still hypotheses.

## Checked part

Ramp.lean proves the affine budget on genuine open sites by Wave.vacancies. RampScan.lean passes from those sites to the uncovered portion of either strip. Its greedy scan selects the longest jump covering the first remaining occupied point, erases its label and rules out any later jump that covers that point.

On the 512-cell grid let every interval of length L contain at most (A+B L)/C holes. At endpoint p keep any nonnegative lower estimate d for the excess C H−B L on some interval ending at p. Start at d=0. To leave g sites uncovered before the next jump, require d+C g≤A+B g. After jumping to y, retain any d' between zero and the truncated value d+C g−B(y−p). This applies to any interval ending at p, not just the initial prefix. It prevents many consecutive jumps crossing near-maximal gaps. The witness search ends if the entire remaining segment can be vacant. For each new token its anchor is the larger of the current position and the token's own start.

## Numerical pilot

Rolling.cpp is the full suffix scan and Adaptive.cpp prunes suffix ranges by testing their union of projected masks. Rounded floating evaluations are diagnostics. The pilot assumes one missed test t after the named triple j, no middle misses and no other post misses, t≥j+10 and t≤26. The numerical grid doubles every site, interval and gap, using C=64 and rounding d down in steps of 128. Its previous-anchor lower bound follows from the previous endpoint p. At nonzero p the half-length of the previous token is the largest power of two dividing p. The token therefore starts at p minus twice that half-length. Remaining label counts use q at zero, q−1 past zero and q−2 past 512, since no single token from the origin reaches past 512.

For a left token (c,x), c≤8, 0≤x<2^c, write I=[(2x−1)2^(9−c),(2x+1)2^(9−c)). The target at depth 10 has coordinate 1024+y. A helper booked at t+10+d for d≥1 can only occur in I if

    1024+(1024+y)2^(d−1)+[0,2^(d−1)]  meets  2^(d−1) I   modulo 2049.

For d=0 require x=0 and y≥1024−2^(9−c). The default pilot defines K as an upper bound on the number of exposed labels booked at t+10 through t+17. If h of these are booked at t+10, only the initial jump can use such a label. The other K−h short labels may be removed one at a time. The infinite-horizon surrogate d=8 means the site at t+18 is fixed, requiring t≤26. The optional Adaptive argument d=6 instead stops at t+16 and only needs appointments through t+15. This variant permits t≤28 with an appropriate vacancy profile.

For each possible prefix span and each fixed lag, prices at one depth sum by maximum-weight separated positions with separation 2^max(0,c+2−d), capped by the number of positions. The rate is at most 1/(2^(u−max(0,c+2−d))−1) when the exponent is positive, otherwise 1. Sum over depths before optimizing the lag. A prior timestamp giving span 9 at depth r−2 also gives span 10 at r−1 and makes smaller depths unavailable. Include one exceptional label per timestamp plus up to three for the named pins at r=12−(t−j). The fixed h and K−h limits are charged by independent nonnegative Lagrange multipliers. For each pair of multipliers use the maximum adjusted price for each label. Charge q copies of the default price plus only positive excesses for the exceptional groups. This preserves a single appointment choice per label within the sum over possible depths.

The 768-strip upper price includes an additional unbooked right exception, its local price times the 512 continuation. The printed 512 price is the **total** when there is an activation at t+1. Subtract an already included base before using a per-activation increment. All prices are in units of 1/1024. Columns are q, age, K, 768 price, 512 price, maximizing y for each, then maximizing h for each.

    P=Uniform2754ChainCompactWindow
    clang++ -O3 -std=c++17 "${P}Rolling.cpp" -o "/tmp/${P}Rolling"
    clang++ -O3 -std=c++17 "${P}Adaptive.cpp" -o "/tmp/${P}Adaptive"
    python3 -B "${P}Rolling.py" 20 13 12 6 1
    WINDOW_ROLLING="/tmp/${P}Adaptive" python3 -B "${P}Rolling.py" 20 13 12 6 16

These two commands agree to eight decimal places at all seven K, with 1,024 versus 125 bucket evaluations. For q=20, t=13, age=12 and K=0 through 6 the respective 768 prices are 0.4284, 0.8334, 1.4722, 2.2244, 3.0094, 3.8163, 4.6916. The 512 prices are 12.1506, 18.3107, 21.3814, 22.9410, 24.5007, 26.0603, 27.6199. The maximizing suffixes for nonzero K are 256 and 1022 respectively.

## Still conditional

The full physical implication for projected positions beyond lag 11, static assignment of pre-spans, weighted interval price, integer rounding and the transfer to full account sums require proof. The isolated scan has no later marks or earlier debit factors, leaves out the late transition t=27 through 35, and does not supply a single uniform price. In particular it is not valid to substitute a mean K into the table. Density.py measures a z^d tilt in the final three blocks, where d is the transfer arrival index. That sensitivity neither proves K=d nor gives a bound on individual histories.

## Six-slot and paired sensitivity

RampStep.step now connects the genuine vacant prefix, first occupied site and rounded next reserve. ConditionalOrders.lean proves the nonmultiplicative induction. The theorem Conditional.account accepts a price depending on the entire current marker list. Conditional.waive stops the comparison at the current list, and Conditional.conventional recovers the old product interface from any multiplicative majorant. None of these theorems certifies the numerical rows yet.

The screen for the diagnostic loads 16,20,24 varies age=min(12,t−j). It uses the vacancy conditions for the first such t and six potentially charged slots t+10..t+15. The step t+16 must be available for the uncharged class, hence t≤28. Earliest additionally resolves the number booked at t+10. FirstTwo keeps the count at t+11 as zero, one or at least two. Their TSVs in /tmp under the corresponding Study directory have q, age, K, count at t+10, optionally count at t+11 capped at 2, and two **total** quotes. The two counts must be consistent with K. The old fixed K=2 Profile callback has three age classes and deliberately stressed the later quote by 2.8 on the base and 1.4 on the increment. These multipliers were a diagnostic scenario rather than bounds. Reproduce the isolated rows via

    P=Uniform2754ChainCompactWindow
    for suffix in Adaptive Earliest FirstTwo TailProfile; do
      clang++ -std=c++17 -O3 "${P}${suffix}.cpp" -o "/tmp/${P}${suffix}"
    done
    export WINDOW_ROLLING="/tmp/${P}Adaptive"
    python3 -B "${P}ProfileBuild.py" 16 20 24
    WINDOW_LOAD=10 python3 -B "${P}ProfilePilot.py" 20 16 24
    python3 -B "${P}Earliest.py" 20 16 24
    python3 -B "${P}FirstTwo.py" 20 16 24
    python3 -B "${P}TailPilot.py" "/tmp/${P}Tail" 20 16 24

For t=29..35 TailProfile switches to a blind suffix for ordinary helpers with no exposure. Selected off-center labels, whose terminal coordinates must lie in the useful offset set, instead stop at the terminal observation. The diagnostic uses 0 to 2 such labels, up to six short slots, and only nine sampled target suffixes by default. The columns are q, age, t, K, selected count, total 768 and total 512. For an adaptive sweep set BUCKET=16. The participant cap and arrival cap have to be handled independently in the final accounting.

For two post misses u<t and no middle misses, hold m marks from the later scan with endpoints e satisfying u+10≤e≤u+15. For each m first compute the earlier conditional price. Feed the vector of these prices to the later scan. A jump selecting a mark with such an endpoint increases the continuation index by one. A waiver uses the price at the present index and adds no marks. This permits a price that is not exponential in m. The right-hand exception also increments the index if appropriate. SparseBand uses the sibling band. In the pilot Δ=t−u≤10, M=2^c′ for the later mark and Q=floor((1024+y)/2^(10−Δ)). Its normalized coordinate is 1024+M(Q xor 1)+v for 0≤v≤M. SparseFuture also uses the tighter scheduled band for Δ≥11. At e=u+10 only a position-zero earlier left token can be used, and its allowed translated coordinate w must satisfy 1025−2^(8−c)≤w≤1024. The final proof needs the per-label distinction between future marks, scheduled appointments, pinned labels and the unmarked class.

    P=Uniform2754ChainCompactWindow
    for suffix in SparseBand SparseFuture SparseFinal; do
      clang++ -std=c++17 -O3 "${P}${suffix}.cpp" -o "/tmp/${P}${suffix}"
    done
    clang++ -std=c++17 -O3 "${P}SparsePair.cpp" -o "/tmp/${P}SparsePair2"
    python3 -B "${P}SparseRun.py" 20 16 24
    AGES=12 K=1 python3 -B "${P}SparseFinal.py" 20

SparseRun writes /tmp/Uniform2754ChainCompactWindowPairStudy/{q}-{age}-{K}.tsv. SparseFinal writes the analogous FinalStudy. Columns q, Δ, b00,b01,b10,b11 are total charges in 1/1024², with the first activation flag for the earlier position. The first script freezes the previous price for m≥4. This is only an exploratory screen. The second charges full mass for m≥8. Both still sample nine suffixes, assume the same K on both slots, omit mixed middle/post cases, and leave the short terminal horizon to a separate treatment. The all-suffix, all-K weighted comparison, including three or more misses, remains open. All scripts with Study or Pilot directories reuse existing rows. Use a clean directory or an isolated environment to repeat a run.

## Independent middle rows and mixed diagnostics

For one missed middle position t=j+f, 2≤f≤9, use rank 12−f for the named pins. Two pins only qualify at f+c≥10. The single far pin also qualifies at f+c=9, with prior span 8. MiddleSolo evaluates 10≤t≤28. Its seven columns are q, f, t, K, K0, base, activated total, with K0 the t+10 count. Use the maximum over K0 if it is unavailable. The 1024 files sample nine suffixes. The 64 files evaluate the full adaptive sweep (all 1024 suffixes covered by exact visits or by pruning a whole interval). At q16 and q20 these matched in all 912 rows per load. At q24 individual rows could differ by 2.24 units of 1/1024, about +0.025 μG after applying the solo weights. MiddleTail scans the analogous terminal range through t=35, with seven columns q,f,t,K,m,base,activated total. Here m is the number of selected labels. Both screens retain the earlier charge when K>2 or terminal m>2. The screens leave f=1, t<10, and t=36 to the earlier calculation.

MixedSingle and MixedBuild screen singleton middle and singleton post histories with actual slopes via the LagAlpha files. For each post marker ending at one of the two charged addresses, increase m. Use the price ratio 1+(alpha−1)m up to m=4, then the last relative increase per additional marker. Applies to post positions through 28 only, with extrapolation through 35. The profile beyond age f+10 has no cross-debt. MixedStudy rows are q, mode, f, post age, K, base, activated total. Mixed mode D uses A ratios. These are diagnostics and no mixed credits are assumed.

Trio.py composes three early rows at ordered gaps d,e. It generates a temporary C++ solver from SparseFuture and SparseFinal. The earliest row uses the union of the two future bands. The middle row retains both counts, those already payable to the earliest and those expected from the last. The last row increments each count whose own address interval covers the selected endpoint. At the cap, waive that earlier test for 1024, preserving all other costs. Returned values follow binary activation order 000 through 111, units of 1/1024³. At q20 and K=1, d=2 and e=3, caps six and eight agreed. The first component was 6887.1536. The resulting pressure on the isolated pair of gaps across all j was about 0.052–0.055 μG. That extrapolation uses age 12 throughout. None of these preliminary estimates proves a bound on general clusters.

    P=Uniform2754ChainCompactWindow
    for suffix in MiddleSolo MiddleTail MixedSingle FirstTwo TailProfile; do
      clang++ -O3 -std=c++17 "${P}${suffix}.cpp" -o "/tmp/${P}${suffix}"
    done
    clang++ -O3 -std=c++17 "${P}Adaptive.cpp" -o "/tmp/${P}AdaptiveL"
    python3 -B "${P}MiddleSolo.py" 20
    python3 -B -c "from ${P}MiddleSolo import build; build(20,64)"
    python3 -B "${P}MiddleTail.py" "/tmp/${P}MiddleTailStudy" 20
    for mode in A E; do
      python3 -B Uniform2754ChainRimPostLagAlpha.py 20 "$mode" "/tmp/${P}Alpha${mode}20.json"
    done
    python3 -B "${P}MixedBuild.py" 20
    python3 -B "${P}Trio.py" build
    python3 -B "${P}Trio.py" 20 12 1 2 3 8
    WINDOW_WORKERS=1 python3 -B "${P}AllScreens.py" profile {4..28}
    python3 -B "${P}AllScreens.py" group {4..28}

AllScreens appends only absent loads to Profile.tsv. It fills the local study directories for group runs. Adaptive runs the full suffix search even with bucket 1024. FirstTwoStudy uses a sample in the all-load run except for the original three anchors from FirstTwo.py. The multi-load screens are subject to the same unpaid assumptions about heavy post clusters as Profile.py. The factors 2.8 and 1.4 are working forecasts.

## Proof interfaces

RampWalk defines edges and LocalSum, using one price per fresh label and token and masses conditional on exactly the previously selected marks. RampPay defines the admissible choices including waiver and proves the split. RampPrice.evaluate bounds a whole scan by induction on the set of untouched labels. RampRight.plain and RampRight.separate apply the scan to an activated test and to an unactivated one with a separately priced right-label alternative. They consume Conditional.Credit, so no independence of overlapping tests is assumed. Actual arithmetic tables, including conditional credits in the multi-miss case, require further proof.

RampTrail tracks distinct paid labels, stock and the previous position. RampSheet reduces Fit to a bound at nonzero histories only. RampInvoice.cover and RampInvoice.invoice are in the namespace Length.Backed.Post.Ramp, named cover and invoice. These are firm for the affine gap constraint. For a final arithmetic run set the extra empirical W cutoff high enough that it never binds. At q20 on the isolated early middle rows doing so changed the aggregate by less than 0.000003 μG. At q24 the change was below 0.0047 μG. Reproduce the three comparison tables with Affine.py after compiling MiddleSolo.cpp.

The count of held labels does not by itself survive contracting more than two rows. At q20 with K=1, uniform separation three, and no activation, the count-only forecast for four positions was in the millions of units of 1/1024⁴. A mark at address e may influence a prior position u only if e lies in [u+10,u+15]. Nearest-per-label retention follows from SmallPinFront. Strict expiry is quantitatively important.

For diagnostics only, a further simplification on a row with m held labels is to omit all offers of depths 6,7,8 from those labels. Each covers at most 16 doubled sites by token uniqueness. Increase the affine allowance by 16m. When selecting a held label at any smaller depth, remove its 16-site allowance even for the preceding gap. Its actual depth is too small to have supplied any of these waived deep sites. A formally verified implementation still needs a version of the vacancy bound for the filtered set after a jump. For q20 at K=1 with a single future timestamp at separation 2, this reduced the forecast on a history with six held labels from the full waiver to 61.97 units. Combining this with two exact endpoint counters in TrioDrop gave a q20 K=1 cost of 2102.69 at gaps 2 and 3 (no activation), down from 6887.15 without that modification. The three post rows still require physical prior and terminal compatibility.

The mixed single-post experiment AffineMix charges earlier active middle positions by a product of affine factors. Let aᵢ be the marginal slope/base ratio after taking the worse activation, and mᵢ the number of later markers in the corresponding debit band. For H affected positions the product of 1+aᵢmᵢ is at most (1+Σaᵢmᵢ/H)^H. The argument of this envelope advances by the sum of the affected ratios on each selected marker. The numerical pilot quantizes the advance upward to multiples of one quarter of its largest single value. At the cap it uses the ratio of the new envelope value to the previous one, which is decreasing in the load. The activated total includes the base. Columns q, mode, first, last, age, K, base, activated correspond to the actual pair of named middle positions, or to a singleton for equal first and last. This is a floating screen over sampled target suffixes, not an arithmetic certificate. At t≥29 it is still an extrapolation. A second invocation with final argument 1 uses every middle position from first through last.

    P=Uniform2754ChainCompactWindow
    clang++ -O3 -std=c++17 "${P}AffineMix.cpp" -o "/tmp/${P}AffineMix"
    python3 -B "${P}AffineBuild.py" 20 0
    python3 -B "${P}TrioDrop.py" build
    python3 -B "${P}TrioDrop.py" 20 12 1 2 3 7

These experiments leave open the worst-case charge on multiple overlapping middle/post histories. Until an upper bound is derived the projected 2.8 and 1.4 uplifts should remain estimates.

### Reduced covers and duration-sensitive experiments

RampVoid through RampFinish now provide the filtered-cover step. Ramp.reducedCover and Ramp.reducedInvoice accept arbitrary label-dependent waivers. Every retained jump must pay back its owner's waiver, including when crossing an earlier gap. RampRefund, RampChoices, RampFiltered and RampSeek supply the needed pointwise inequalities. This discharges the filtered vacancy obligation discussed above. It still requires the per-label cutoff and rate bounds, above all on histories where the same helper has several future appointments.

The terminal variant uses only suffixes 0, 256, 512, 768, 1022, 1023, 544, 192 and 64 in the first pass. The early variant samples 0, 28, 256, 512, 768, 1022 and 1023. Both are exploratory. A terminal row lists load, mode, earliest middle position, latest middle position, post age, physical post time, K, selected labels, base and activated total. Mode A also prices mode D. In batch mode the affine manifest has three terminal files per load (1 singleton, 2 pair, 3 full interval for the three-or-more envelope) and two early files (0 singleton and pair, 1 interval). The full interval charges all positions at once using the same f,g as the exact set. This is an upper relaxation of the marker price for any subset with those extrema and those same per-position slopes. Extra j+1 charges outside the interval need separate handling.

    P=Uniform2754ChainCompactWindow
    for mode in A E; do
      python3 -B Uniform2754ChainRimPostLagAlpha.py 20 "$mode" "/tmp/${P}Alpha${mode}20.json"
    done
    python3 -B "${P}AffineBatch.py" build 20

The four-position pilot uses one expiry counter per earlier time. A jump at time t and depth c increases each counter for which the endpoint t+1+c is from 10 through 15 positions after the earlier time. The cap gives a full waiver at that earlier position. Charging every occurrence overcounts repeated contacts of a single helper. ExpiresFresh allows shallow erasure on fresh positions. Quads takes the smaller of these two bounds after both compute the same incoming price array. It outputs 16 prices in units of 1/1024⁴, binary mask order with the earliest activation most significant. A three-suffix pilot uses 0, 1022 and 28. The first age is 12 and the quoted command uses K=1, uniform spacing 2 and cap 6.

    for name in Expires ExpiresFresh; do
      clang++ -O3 -std=c++17 "${P}${name}.cpp" -o "/tmp/${P}${name}"
    done
    python3 -B "${P}Quads.py" 20 1 2 6 3

These probes do not establish a uniform multiplier for larger clusters or end effects. All charges remain in the estimate column until the complete supports and upward rounding are checked.

### Age-ten audit and mixed counters

At t=j+10, a right token can use up to four labels of prior span 9 and then one of span 10. Sort the span list as 9,9,9,9,10,11,… before allocating the most expensive contacts. Adaptive.cpp now uses this order. RightCheck.py verifies the affected half of the target range against the stored numerical maxima, using the full range at q≤6. Across the 75 age-ten profile cells only the q=4 base values changed. The old Pilot, FirstTwoStudy and Tail samples can be conservatively adjusted with RightSort.py. Its additive correction uses the full positive rate difference between spans 9 and 10 on the one misplaced entry, separately on the baseline, short appointments and selected terminal role. An unrestricted base can only rise when the admitted prefix has length 2 through 4. The activated total has no right leg. The age-ten correction does not apply to the age 2…9 middle samples. AuditTail.cpp independently compared the geometric flags in AffineTail and MiddleTail with every off-center useful terminal coordinate and both parities. Per solver there were 3,670,016 flag tests, no missing entries and 4,799 additional entries admitted by suppressing the parity condition.

WindowInteger connects the affine post-debt line to the earlier charged step. At a single earlier position let the unactivated price and activation increment be b,g and the corresponding extra-exposure slopes h,w. An upper β with h≤βb and w≤βg works for every activation count N by linearity. Use the linear prices b+gN, h+wN here. The final replay may raise the base to b+(1+g)^N−1 and the slope to h+(1+g+w)^N−(1+g)^N. Applying β after exponentiation would generally give a different constraint.

For a single post mark at depth c and endpoint e=t+1+c, each earlier middle position u is debited when e−u is 10 or 11. There is also lag 12 at e=45, which is out of scope here because t≤35 and c≤8. If the earlier middle positions are fixed, each mark therefore adds at most two counts. Discrete.py stores the sum of these counts. Sort every marginal ratio (1+βᵢ(r+1))/(1+βᵢr), over positions i and integers r≥0, in descending order. The largest k ratios dominate a product with exactly k increments. At capacity 8, the next one or two ratios bound each overflow of one or two increments. The numerical pilot truncates each position's list after 10 ratios. The decreasing sequence ensures no omitted ratio can raise the first ten.

Long.py extends a single missed test with no later markers. For t≤26 and a booked endpoint at t+16 or t+17, require the projection masks at d=6 or 7 and use that depth's stride. This does not reduce the K budget. Take the larger of those two and the unrestricted d=8 price independently at each prior rank. Here t+18≤44, so the endpoint can be unrestricted even at 44. LongBuild writes LongFirstTwoStudy, LongPilot and LongMiddleSoloStudy for that restricted range. LongCases evaluates the original affine and the discrete upper potentials for each mixed row on the same suffixes with this longer projection, taking the smaller output per activation. LongFence is the narrow comparison using the original 128 spend grid for f,g=1,9 or 1,6 or 3,5. LongCases and Discrete use the coarser 512 spend grid and sampled suffixes. AffineQuick uses three suffixes and capacity 4, AffineFive tests singleton K through 5, and AffineThree assumes exactly three middle positions by taking the largest possible interior contribution at each depth, along with the known endpoints. The Quick, Five and Three pilot scripts preserve the original sampled ordering, so all three remain sensitivities.

    P=Uniform2754ChainCompactWindow
    python3 -B "${P}RightCheck.py"
    python3 -B "${P}RightSort.py"
    python3 -B "${P}Discrete.py" build 20
    python3 -B "${P}Long.py" build
    python3 -B "${P}LongFence.py" 20
    python3 -B "${P}LongBuild.py" build 20
    python3 -B "${P}LongCases.py" build 20

On q20, f=1 g=9, mode A, age 10, matched seven suffixes and original spend grid, the unactivated costs at K=0/1/2 with the unmasked d=6 baseline were 1052.16/1055.58/1059.01 by the original formula and 7.95/23.38/100.79 by the discrete formula. With the d=6,7 masks and d=8 baseline, the corresponding values were 3.27/12.04/90.57 and 5.88/16.03/32.98. These are one row in units of 1/1024. Prices above 1024 are vacuous and can be capped only when the corresponding full-waiver argument applies. The geometry, the untested suffixes, slots beyond each finite K roster and multiple post clusters remain separate obligations.

### Mixed clusters and scalar expiry count

ClusterFold and ClusterHits package an alternative to a vector of clocks. For middle positions A, charged post positions R, and a suffix J of later marks, hits A R J sums every middle debt and each incidence of a future mark endpoint 10 through 15 after a member of R. The post increments depend on endpoint time, so a new marker outside an earlier slot's band never advances that slot. Different earlier lists with equal totals share the same conservative price. This loses information about how the total is distributed over the older clocks.

Write P(k) for a bound with k such future incidences. Keep values 0…C and continue geometrically as P(C)·R^(k−C) for k>C, R≥1. Cluster.roll shows that a step at k>C pays the same price as a step at C times R^(k−C). Each retained marker adds the number of earlier eligible positions to k, with the same overflow rule. On closing a new charged time t, let m be its number of future incidences. Compute a finite price matrix indexed by k and m, include a full-waiver column at the m cutoff, and take a monotone envelope along totals k+m. At the cap reserve the maximum over all cells beyond C after division by R^(k+m−C). Cluster.close proves sufficiency of finite cell comparisons. The initial middle product is bounded by the discrete increments described above. The post row optionally keeps K short appointments, a selected terminal count, and a separate cap on future marks. A final single price uses k=0.

The terminal menu can represent activation at all four positions with one scan per position on a fixed trajectory. Use the largest ratio of activated to ordinary over the finite counters at each intermediate step. Cluster.scale verifies that this ratio controls geometric overflow as well. The last step needs only the ratio at zero. Control of the underlying physical step, including its linearity in the prior invoice, remains a separate obligation.

    P=Uniform2754ChainCompactWindow
    python3 -B "${P}Cluster.py" build
    python3 -B "${P}ClusterTail.py" build
    python3 -B "${P}ClusterPool.py" build
    python3 -B "${P}ClusterPool.py" 20 1 1 3 6 24 16::28,30,32,34
    python3 -B "${P}ClusterMenu.py" 20 1 1 3 6 29,2 32,2
    python3 -B "${P}ClusterCross.py" 1 1 3 8 6 36

ClusterPool and ClusterMenu use the unmasked horizon at 44 for t=27,28, at t+18 for t≤26 and projected schedule or marker contacts at intermediate horizons from t+16. A selected off-center label at t=29…35 uses the separate terminal mask. ClusterTail's single-row controls at q20 K=0…2 and selected count 0…2 agreed with TailProfile to 5e-9. ClusterLate compared 210 control rows at t=36…42 with the independent, upward-rounded PostTail implementation to within 5e-9. These tolerances are in 1/1024 units. All three-suffix cluster runs are diagnostics. In particular neither isolated numerical examples nor these cross-checks certify the size of a charge for the full support.

For q20 age 12 and one short and one selected terminal allowance, the four-position spacing-two pilots at t=28,29,32 gave unactivated values 1198.40, 1412.83, 0.22349 in 1/1024⁴. The corresponding direct aggregate contributions are small because these patterns have tiny weights. ClusterCross tests the mode E subset in Uniform2754ChainRimPostLagCrossReport.csv with one middle and two later charges. Its columns are load, earlier time relative to j, j, first post age, gap, K, selected count, suffix samples, initial invoice capacity, future count cutoff, four activation cells (00,01,10,11), old and candidate ordinary contribution. Check nonnegative first and mixed finite differences before using a response matrix as a direct positive upper charge.
