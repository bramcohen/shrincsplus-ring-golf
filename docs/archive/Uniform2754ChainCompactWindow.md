# Charging unserved tests after the three named pins

The local lemmas listed below have Lean proofs. The outer replay remains a mathematical pilot. No rebate has been authorized. All displayed prices are upper-price targets in units of 1/1024 of conditional mass. Lower is better. The last column of replay tables is remaining unscaled μG, so higher is better there. The current central D2B ceiling is 2911.4955162 μG and the stress ceiling is 2656.7551545 μG. The old 3061.610 ceiling is retained only in historical script printouts. All scripts named here share the Uniform2754ChainCompactWindow prefix unless stated otherwise.


## Earlier missed tests and later observations

Across all 25 loads the spacing correction adds **9.118023460 μG** to Named. This leaves **2885.310546179 μG** including 1636.973806194 ordinary, 328.830616591 interior and the unchanged 919.506123395 edge. The fixed central headroom is 26.184970021 μG and stress is −228.555391679 μG. The raw gain against Simple + End is 65.264495942 μG. The separate conditional edge gain would give 107.125224756 μG central before any other changes. These figures use the old post-window assumptions. They are the result of PrefixCollect.py with no arguments, which checks and recombines PrefixCollect.json.

The 2876.192522719 forecast below uses a direct first repair across every earlier history. It is **conditional**. A missed test fewer than 11 steps before this repair can invalidate the direct calculation. Use the shifted positive witness bill on those histories until there is a stronger proof. The alternative applies the direct bill at the earliest actual repair u only when every earlier miss s<j has s+11≤u. At q20 this adjustment costs 0.562374855, retaining 3.687844568 of the raw improvement over Simple + End. For comparison, requiring an entirely direct earlier history costs 1.885425167 at q20. No credit from further tuning is included.

To reproduce, use the same environment as Named.py including all three compiled libraries and both repeated-appointment switches. Run PrefixSweep.py DIR 5, then PrefixCollect.py DIR. The last argument to PrefixSweep is a worker count. Each load and mode runs separately, with exact decimal recombination of the printed floating inputs. To archive a complete run once, append the argument write to PrefixCollect. The optional prefix_key callback in Direct.py is off for all existing scripts. Modes A,D,E respectively compute all shifted, spaced shifted, and spaced direct. At each fixed width, age and orientation, compute A−D+E before maximizing. The no-window branch cancels between D and E. Spacing gates the grant at s+1 as well as the missed test at s.

Lean progress is split across the following files, all with the common prefix.

* Thin, ThinBuild.py, ThinRates, ChoiceRows, ChoiceSum, ChoiceBranches and ChoiceEarly carry the actual named site constraints, preserve the terminal priority rule, and sum over minimal terminal witnesses. The smaller j branch has one unrestricted terminal witness.
* Lifetime builds one realized schedule through all 44 tests. It selects the least direct sender, records every off-center entry and keeps every missed test. Occupation identifies the two components of rateAt with physical off-center entries or selected visits. Multiple demand at a common activation still requires the repeated-appointment expansion.
* EarlierBill, Saved, SavedBase and PrefixStep carry the earlier predicate through middle resampling, with a separate treatment of endpoints at 45. Spaced and SpacedStep prove the direct first repair under the spacing condition. SavedPost and PrefixPost expose the same induction with a separate list of later marks and arbitrary additional positive pricing factors for them.

* Ledger and Intent bind the realized accounts at fixed anchor and fixed three labels. LastBranch skips test 43 on each terminal branch that supplies its outcome. Restricted excludes exact terminal centers from noncenter owners and the exact sibling on the repaired-43 branch.
* Priced, PricedFees, PostChain, Reduced, PostDebit and PostTotal extend the argument over later marks. A per-time price multiplies through the list of later observations. At each new observation, multAt pays accumulated fees from earlier tests. Wide, WidePrice and WideWindow supply a sufficient product form for the middle comparison. The extra factors for later marks must be included even when no off-center entry is present.
* PrePaid supplies the earlier grant comparison. UsePairs expands the two demands that can address a common activation, using the falling factorial plus the repeated single demand. WholeRow, WholeBill and ExclusiveBill assemble the physical comparison. Accounts.exclusive now bounds the signal by the sum of account prices conditional on the numerical middle checks and the local post comparison. It uses minimal terminal sets at every age. The benchmark above still uses unrestricted sets for j≤23. At q20 on A, switching to minimal sets for every age costs 0.088404 μG, while additionally dropping test 43 saves 1.002626 μG from that revised price.

The adjacent project Uniform2754ChainRimPostReceipt reduces the local post comparison to an early witness proof for t<36 and terminal price checks. Outstanding are the early proof and viable prices including accumulated mark fees, machine-checked numerical row certificates, and complete contraction of the realized schedule sum with all multiplicities. The archived sensitivity is a floating estimate only. It uses the old post base 2 and activation 16, so it does not settle these obligations.

## First repair and prior pins

The working forecast is **2876.192522719 μG** including the entire unchanged 919.506123395 edge. No separate late saving is used here. The two new local calculations share the same baseline, parameters and outer prices. The second row includes the first.

| Replay across all 25 loads | Ordinary | Interior | Outside total | Raw saving vs Simple + End | Central room | Stress room |
|---|---:|---:|---:|---:|---:|---:|
| First repair | 1646.826396859 | 331.985206939 | 2898.317727193 | 52.257314928 | 13.177789007 | −241.562572693 |
| First repair and prior pins | 1630.552056633 | 326.134342691 | 2876.192522719 | 74.382519402 | 35.302993481 | −219.437368219 |

The separate conditional late saving of 80.9402547357 would bring central room to 116.243248217 before any changes elsewhere. The central and stress ceilings in this document are held fixed to isolate this comparison. Use the combined ledger for changes to other components. Run UnifiedCollect.py and NamedCollect.py without arguments for exact decimal summation of the archived floating inputs. The additional gain from charging only allowed pins is 22.125204474. An optional test of shrinking the eligible size to q−u yielded another 0.465829 at q20 only. It is excluded from the table.

The first selected repair has an empty list of earlier slots. This lets us use the direct categorical bound on it for all exposure counts, without assuming that resampling is valid through a previous repair. Subsequent repairs retain the positive witness argument. Unified.py uses the same terminal charges and donated quarter as Simple, applies the minimum of the local shifted and categorical bounds, and takes the interior maximum once per fixed load, width and age after summing all first choices. This also removes slack from pricing the largest terminal and donated corrections separately.

Named.py further removes certain baseline draws. For each subset of surviving labels, order ordinary labels first, the unique older far pin next, and the remaining older pair last. If the rank is less than q−3 the assigned baseline is unrestricted. Rank q−3 must wait until d+c≥9 and the final two ranks until d+c≥10. Erasing labels can only move a remaining label earlier. Independently at each depth c, assign each surviving label an uplift rank by its effective pre-span, subtracting one when the label has a short endpoint. For at most v short endpoints the descending price at index x is bounded by H[x] when x<v and min(H[x],R[x−v]) otherwise. H is the all-short price and R is the all-long price. Thus we keep all ordinary and uplift draws without constructing a joint distribution of the ranks across depths. The categorical rule is a one-sided comparison of tails, not an assumption that actual physical histories are independent.

Draw.cpp convolves the auxiliary laws with unsigned 128-bit accumulators. Each completed row has total mass exactly 2^52. Each output is rounded up at scale 2^52 before the next row. The integer first-only audit compared all 7,650 local prices after minimization against the floating diagnostic over 25 loads, nine ages, both orientations and all exposure counts. Named.py uses the integer version throughout local pricing. The ordinary and interior outer contractions remain floating estimates.

To reproduce, build the Exact and Tensor libraries as in Reproduction below. Use a fresh output directory. On large loads run separate processes only when enough RAM is free.

```sh
P=Uniform2754ChainCompactWindow
export WINDOW_REPEAT_MARKERS=1 WINDOW_REPEAT_ORDINARY=1
export WINDOW_DRAW_LIB="/tmp/${P}Draw.so"
clang++ -std=c++17 -O3 -fPIC -shared "${P}Draw.cpp" -o "$WINDOW_DRAW_LIB"
root=$(mktemp -d)
python3 -B "${P}Draw.py" {4..28}
python3 -B "${P}TrayAudit.py"
python3 -B "${P}Unified.py" "$root" first {4..28}
python3 -B "${P}Named.py" "$root" {4..28}
python3 -B "${P}UnifiedCollect.py" "$root"
python3 -B "${P}NamedCollect.py" "$root"
```

TrayAudit.py independently checks all local price hypotheses for both modes with integers. The audit covered 7,650 tables, 120,344 price comparisons and 21,432,600 payments. The three baseline classes and seven distinct thresholds suffice. A smaller survivor cap takes prefixes of the same laws.

TrayReady.lean exports Traffic.trayReady, which deduces Segment.sufficient from the numerical trayCheck hypotheses and a bound on the convolved fee. Pinned supplies the actual rate comparison. Tray and TrayCost handle all erasures and assignments. Premium removes the need to test all rank vectors by checking one column at a time. Corners proves that the seven thresholds suffice. TrayInvoice permits the same cap after the first head, avoiding reindexing. The integer audit is independent of Lean. Formalizing the actual dyadic fee and the numerical table checks remains open.

## Repeated debit and donated quarter reconciliation

All following entries include the earlier singleton correction, use grades 110 through 175 percent and pay for both possible earlier times independently when the same later occurrence can count twice. The base is 2849.058514. Higher cost consumes more of the 2911.4955162 ceiling. The separate edge improvement is excluded from all columns.

| Mode | Change from preceding baseline in μG | Cost | Central room | Stress room |
|---|---:|---:|---:|---:|
| Repeat | +39.717883 vs singleton | 2888.776397 | +22.719119 | −232.021243 |
| Extra | +70.409106 vs Repeat | 2959.185503 | −47.689987 | −302.430349 |
| Tight | +68.544388 vs Repeat | 2957.320786 | −45.825269 | −300.565631 |
| Simple | +61.613356 vs Repeat | 2950.389753 | −38.894237 | −293.634599 |
| Replace | +59.748639 vs Repeat | 2948.525036 | −37.029520 | −291.769881 |

The comparison baseline is **Simple plus the terminal correction**. The alternative first-slot changes in the table do not stack. Across 25 loads EndCollect.json adds 0.083892011897 ordinary and 0.101396676575 interior, using the maximum change over fixed orientations. This prices all eight possible right labels instead of four at t=35,36. It also pays three tariffs at t=36, c=8, where the fixed last turn makes site 45 depend on site 44 and an earlier repair at t=33 is possible. The revised outside cost is **2950.575042121**, leaving −39.079525921 central or −293.819887621 stressed. Adding the separate 80.9402547357 improvement leaves **41.860728815** central before new duty or integration charges.

Extra and Simple discard [0,512) when a pin can donate the first half. Without the opposite marker there must still be a depth-one marker or enough covered length at depths 2 and up in [512,768). At the first slot under the opposite branch an appointment at t+1 already gets full price. The discounted case uses only the unbooked histories. Extra and Tight retain 25/1024 on top of the donated charge. Simple and Replace substitute the new price for both the immediate and deep cases, leaving the independent 1/128 contribution on the other branch alone. Tight and Replace use the categorical estimate on the donated quarter at zero exposure, saving just 1.864718 across loads.

Comparison.py checks the decimal inputs in Comparison.json against Replay.json. The total uses the maximum interior increase for each fixed width, j and load before summing. Local prices are integer ceilings. The outer contraction and orientation differentials are floating pilots. Extra.py differentiates the transfer only at the first activated slot, which occurs linearly, and restores the multiplier after positive coefficient reconstruction. A last-slot grant has zero derivative if it replaces that charge. Repeated ordinary activations use the sum of equal-label and distinct-label terms.

To regenerate with the native libraries from the performance section, set WINDOW_REPEAT_MARKERS=1 and WINDOW_REPEAT_ORDINARY=1, then run in the trade2755 directory. The 25 loads can be sharded across processes.

```bash
p=Uniform2754ChainCompactWindow
export WINDOW_REPEAT_MARKERS=1 WINDOW_REPEAT_ORDINARY=1
python3 -B "${p}Sweep.py" "/tmp/${p}RepeatScan" {4..28}
for q in {4..28}
do
  python3 -B "${p}Extra.py" "$q" > "/tmp/${p}ExtraQ$q.log"
  if (( q >= 16 )); then python3 -B "${p}GiftTight.py" "$q" > "/tmp/${p}TightQ$q.log"; fi
  python3 -B "${p}Replace.py" "$q" > "/tmp/${p}ReplaceQ$q.log"
  python3 -B "${p}Replace.py" --direct "$q" > "/tmp/${p}SimpleQ$q.log"
done
python3 -B "${p}Comparison.py" /tmp
python3 -B "${p}EndDelta.py" "/tmp/${p}EndScan" {4..28}
python3 -B "${p}EndCollect.py" "/tmp/${p}EndScan"
```

The first 12 categorical quarter prices equal the shift estimate after taking the minimum, so Tight uses Extra there. Use a fresh output directory when changing rates. Sweep.py resumes any complete q files.

### Proof interfaces

* Sparse, Segment, SegmentCost, Selective and Receipt turn a cover into a sparse positive bill. The first charged depth determines the left endpoint of the remaining interval. The receipt remains invariant under changing an absent label.
* Local, Pool and Heads prove the eligible-pool reduction, exclusion of scheduled centers and pooled rates at t≤32. Physical, Gift and Invoice prove the 768 plus erased 512 formula, the donated quarter price, and the granted 512 price from per-depth numerical obligations. No product of disjoint-interval estimates is used.
* Reserve, Witness, Backed, BackedReceipt and Market separate weights carrying prior repair restrictions from weights that can be resampled directly. Clause is a positive witness with at most one selected token per label. Escrow.pay turns bounds on each exact list of selected tokens into pooled prices inflated by the corresponding product of tariffs. The shifted recurrence and the receipt then use the positive witnesses. These lemmas do not assume unrestricted resampling in the presence of earlier repair constraints.
* Remote and MixedEnd prove the mixed terminal rates. Left labels outside the short set must avoid ten-step exposure. Both sides require exclusion of later marks and independence outside the short set for labels off center at 44. A center at 44 is handled separately by the schedule. EndGap and ReceiptQuote reduce t=35 to the 16-cell waiver and one shallow charged prefix. LastCase and LastPaid handle t=36 via a separate band argument. Last.close combines the two residuals with the right price given the prior marked bound. JointInvoice proves the corresponding disjunction rule at arbitrary time. All these are local results pending assembly.
* Slot.lean exports `Length.Backed.ordered`. This proves the product bound on any descending list A in j+1 through j+9 from one local Slot certificate per reachable marked order. Sides.lean handles full price, the donated quarter, the ordinary segment receipt, the t=35 strip and the last band. Packet combines numerical profile prices with segment receipts. Concrete numerical instantiation of the sheets and outer aggregation remain open.
* Orders, Induction, Chronicle, Path and Anchored prove this composition. The initial list Z contains only anchors at j. OnPath consumes the greatest time t, appending a batch M of newly reserved labels to the front of the current mark list L. At the preceding times it invokes induction on every exact M, including the possible single opposite marker. SmallPinDebit and SmallPinIncrement factor out the price changes. Each depth c is charged the product of the applicable tariffs at the earlier slots. The original anchors add no multiplier. The remaining Slot hypothesis uses weightedCost with L, without imposing any earlier repairs. Neither disjointness nor independence across slots is assumed.
* Menu, Sheet, Split, Filtered, First33, Heads33, Menus and Whole reduce the local mixed rates to profile inequalities. Short right labels are filtered by eligibility, so charging a shorter right endpoint does not use a label already counted in the ten-step group.
* Debts, Marginal and Exposure bound the physical count by actual scheduled records plus the later marked occurrences. AllRows and Flexible prove the induction under local certificates. At each slot the proposed price must satisfy the affine bound with all exposures and, when later marks are possible, the geometric bound with the corresponding tariff. Flexible permits a direct repair proof only when the list of earlier slots is empty.
* ShortRanks and EnvelopeRanks prove the short-endpoint order statistic. NamedRanks proves the pin ordering and eligibility implication after any erasures. Padding and Rect permit unused independent draws and arbitrary, separately injective assignments to the columns of a rectangular table.
* The terminal case needs its own argument. Horizon.py reruns j≥24 with a deliberately shortened horizon for every label. For q20 this raises the ordinary and interior contributions from 27.966 and 7.916 to 548.942 and 260.782. Preserving a full pre-span for labels independent of the terminal event is essential. This sensitivity test is outside the ledger.

## Earlier reconciliation

The following numbers are for all q through 28. The separate edge calculation is excluded. The table uses 2911.4955162 centrally and 2656.7551545 under stress. Costs are in μG. Positive room is favorable. All rows are conditional sensitivity estimates, including the best row.

| Direct.py argument | Additional assumptions | Total cost | Central room | Stress room |
|---|---|---:|---:|---:|
|−4|One grant, pure depth-two estimate, baseline pre-spans, E at least t+12|2650.823136|260.672380|5.932018|
|−5|Older named markers and direct schedule, E at least t+12|2684.781261|226.714255|-28.026106|
|−6|Terminal guard, up to eight shortened labels on both branches|2914.458794|-2.963278|-257.703640|
|−8|Separate four ordinary and eight joint pivotal labels|2819.321898|92.173618|-162.566744|
|−9|Minimal witness classes 0, 1, 2, 3 or more|2685.966771|225.528745|-29.211616|
|−10|As above, round up to 1/65536|2665.632092|245.863424|-8.876938|
|−11|Also force one exposure at t+11 for each t≤32|2903.365679|8.129837|-246.610524|
|−15|Instead multiply all ordinary arrival charges at t+11 by 1.25|3474.804476|-563.308960|-818.049322|
|−18|One delayed rate per t+11 ordinary appointment, ignoring marker overlaps|2708.386694|203.108822|-51.631540|
|−212|Also pay later markers at a factor of 1.12, ignoring t+10|2775.683581|135.811935|-118.928426|
|−312|Cap both t+10 and t+11 shortening, and later markers, flat 1.12|3091.263481|-179.767965|-434.508327|
|−512|Separate first and last active slot, graded tariffs and width-two waiver|2884.259621|27.235895|-227.504466|
|−512 + Gain|Also sharpen singleton prices, using minimum interior gain|2849.058514|62.437002|-192.303359|

The archived 25-load scan is Uniform2754ChainCompactWindowReplay.json. Run `python3 -B Uniform2754ChainCompactWindowCollect.py` without arguments to verify every total against its decimal inputs. Range totals are 1629.536980 ordinary + 335.216518 interior + 919.506123 other. The singleton gain is 29.499953 ordinary + at least 5.701154 interior. Exact decimal summation does not certify the floating transfer estimates.

Run `OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B Uniform2754ChainCompactWindowDirect.py -9 -10 -11`. Columns are mode, q, maximum ordinary and grant price in units of 1/1024, dummy zero, running ordinary and interior contributions, total including 919.506123395 μG from other sources, central and stressed room under the displayed ceilings, elapsed seconds. The prices are integer-ceiled before the floating outer contraction. Mode −10 gives 1465.755023 ordinary and 280.370946 interior. The assignment of the paid or free rightmost label, early first coincidence, D.times, D.starts, other repairs and t+10/t+11 interactions still require a joint comparison.

### All-slot replay and residual proof obligations

Affine.lean verifies Delayed.tariff for a mixed count from the two endpoint bounds. The ordinary and interior rates in this section sum across loads 4 through 28. Add 919.506123395 μG once. Direct.py mode −312 is the first row accounting simultaneously for both delayed appointments and later markers. The earlier rows omit at least one of these charges or deliberately exaggerate its price.

1. Ten.split enumerates u short exposures at t+10 and v at t+11 with u+v equal to the number of actual debits. Only x=0 can be useful at t+10. Waive its first 16 cells to discharge all depths c≥5. Pay at most one shallow prefix by choosing the shallowest c<5 and require [512/2^c,w) from the remaining pool. The ordinary pool has at most v labels exposed at t+11. Each sum over n labels uses at most the v largest uplifts H−R in the first n positions, with R and H both decreasing in the pre-span order. This is a bound on a sum, not an individual rank bound. The adjacent grant branch still requires nonright coverage of width 512.
2. When the total number of available t+10 and t+11 debits is zero, use a width-two waiver instead. This relies on including deep exposures in the record count unless they have already been used by another obligation. A duplicate t+10 use assigned instead to the preceding slot must have c=8 and x=0 by the consecutive-slot lemma. Simply observing zero paid shallow records is insufficient.
3. Let r(k) be a single price column after k additional exposures. If a later marker may pay for an exposure, let b=max_m r(m)/λ^m. Otherwise b=r(0). In either case use h=max(0,max_{k>0}(r(k)−b)/k). Then r(m+d)≤λ^m(b+h d) for m later markers and d ordinary exposures. If h≤(λ−1)(b+hd), then b+h(d+m)≤λ^m(b+h d) by induction on m. Otherwise λ^d b≤b+h d by induction on exponents through d, so the pure marker inequality suffices.
4. Twins.py expands the positive product of earlier affine prices via signed evaluations at b and b+h. If both available earlier slots demand the same later time, pay the number of ordered distinct assignments by a falling factorial. This requires assignment-level uniqueness before relaxing rates or summing labels. Delayed.lean and Grants.lean prove algebraic pieces. Physical comparison, including the assignment to a unique offer, remains open.
5. Range.py mode −512 separates schedules by actual first and last selected repairs f and ℓ. Price the exact interval by differences of four restricted evaluations for [f,ℓ], [f+1,ℓ], [f,ℓ−1], [f+1,ℓ−1]. Use a single difference for a singleton and add the empty set once. At relative time d only marker depths c with d+c≥9+f can be charged. A marker paying an earlier debit at time s has c≥9+s−ℓ. Therefore each available marker can be charged at a common nondecreasing depth tariff using λ_{9+s−ℓ} on the earlier obligation and λ_c on the later marker. The default tariffs by depth 1..8 are 1.10, 1.10, 1.12, 1.15, 1.25, 1.35, 1.50, 1.75.

### Singleton improvement

Use a sharper bound when exactly one repair is active and costs have no exposure increment. Compute both the original and new price at k=0. Choose the smaller, then recompute the slope h from all k>0 prices. Reducing the base can increase the slope and the only claimed improvement is the net difference after evaluating both. Gain.py compares all orientations at the same j. For the interior maximum, the minimum old-minus-new difference over orientations is a valid lower bound on the improvement. No terminal change is charged.

For a remaining set of n labels let β_c be the regular rate at pre-span 11 for c=2..8. Each comparison draw has width 2^(10−c) with mass β_c, otherwise 2. The actual label i can have conditional rate ρ_i(c)>β_c. Use an additional independent categorical increment per label and depth d. Write Δ_i(d)=max(0,ρ_i(d)−β_d). To test whether the width reaches w_c=2^(10−c), let B_c=1−Σ_{j=2..c}β_j, and U_d be a bound on Σ_{j<d}Δ_i(j), obtained from separate per-depth maxima. The extra draw at depth d≥2 reaches w_c−2 for c≥d with probability

    v_i(d,c)=min(1, Δ_i(d)/(B_c−U_d)).

Use zero if Δ_i(d)=0, and one for positive Δ_i(d) with nonpositive denominator. Use zero for c<d. These tails define a nonnegative law since they increase with c. Holding the entire B_c fixed through the product is important. The probability of missing w_c is at most B_c times the product of 1−v_i(d,c) over d≤c. The product is at most max(0,B_c−Σ_{d≤c}Δ_i(d)) by induction. The sum of all independent comparison draws therefore suffices. The dependence of physical labels does not need to be removed. Each pivot inequality is conditional with the remaining labels held fixed. The extra laws can be permuted across labels, so each depth can use its own worst n rates.

* Dominance.lean proves markerTail and dominated for any family of conditional Rates.
* Convolve.lean proves a one-site convolution step. Law.lean proves allFees and permFees.
* Excess.lean proves the generic product bound and excessTail. Blend, Transfer and Categorical prove the full conditional law comparison from Basket.pays and Rates. Ranks proves the per-depth rank bound and injectivity for a prior. Individual numerical baskets and their physical hypotheses still need instantiation.
* Atoms.py uses integer ceiling on a 2^52 scale for both tail construction and convolution. It matched the independently implemented floating pilot on all 450 final rounded rates. In Categorical.py, use only the excess option for this comparison. The other choices are diagnostics without the required order-free guarantee.
* First.py tests extending the categorical charge to the earliest repair of a longer interval. It uses a sorted rank bound on rates with up to v shortened labels. This diagnostic contributes zero to the reported forecasts.

### Reproduction

Run from trade2755. The shared object names are suggestions. The Tensor acceleration is for floating exploration only. The native integer kernel uses unsigned 128-bit intermediates and matches the Python recurrence on the NativeAudit test set.

```sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export WINDOW_EXACT_LIB=/tmp/Uniform2754ChainCompactWindowExact4.so
export WINDOW_TENSOR_LIB=/tmp/Uniform2754ChainCompactWindowTensor2.so
P=Uniform2754ChainCompactWindow
clang++ -std=c++17 -O3 -fPIC -shared "${P}Exact.cpp" -o "$WINDOW_EXACT_LIB"
clang++ -std=c++17 -O3 -ffast-math -mcpu=native -fPIC -shared "${P}Tensor.cpp" -o "$WINDOW_TENSOR_LIB"
python3 -B "${P}NativeAudit.py"
python3 -B "${P}Atoms.py" $(seq 4 28)
python3 -B "${P}Gain.py" $(seq 4 28) > "/tmp/${P}GainExact.log"
python3 -B "${P}Sweep.py" "/tmp/${P}Scan" $(seq 4 28)
python3 -B "${P}Sweep.py" "/tmp/${P}Scan" summarize
python3 -B "${P}Collect.py" /tmp
```

Sweep skips finished loads. Use a fresh folder on changing tariffs or environment. For the historical comparisons, call Direct.run(mode,loads) once per disjoint list of loads. Collect reads cumulative worker logs named SlotsAll?.log (−18), CombinedAll?.log (−212), and Joint?.log (−312) with the same prefix P and one worker identifier replacing each question mark. Each final result uses the actual load keys. To regenerate the archive after all five scans, run `python3 -B Uniform2754ChainCompactWindowCollect.py /tmp Uniform2754ChainCompactWindowReplay.json`. The collector refuses to serialize incomplete scans.

### Positive witness decomposition at the terminal

Fix the centered labels Z. For each other set S disjoint from Z require that Z together with S covers all demanded bits, and that removing any member of S loses a bit. Use the positive sum over these S. This overcounts histories with several minimal choices. It makes the indicator independent of changes to any endpoint outside Z union S, so only S may require an off-center terminal premium. Each member owns a private demand bit. There are at most four for the guard and eight for the joint guard. Work on the joint branch assumes the no-direct endpoint exclusion used in DestinationJoint.bank. Individual masks in S cannot repeat. Minimal.py sums the distinct minimal mask families by cardinality and the remaining deficit after the centered labels. The label count factor for k selected labels is

    k! · Σ_l binom(q−z−j,k−l) binom(j,l) g^l,

where j is clipped to q−z, g is 4 for guard or 8 for joint, and the remaining weights are encoded in family(). MinimalAudit.py checks each sign and all 4,495 rows of each bank for q=0 through 28 using exact integers and fractions. It also verifies identical center-only prices. Maximum overcount factors are 1.053911 (guard) and 1.170586 (joint), at q=28, z=0, j=28. This is an independent numerical comparison, not a Lean proof for the tables.

At t=35 every useful off-center marker through c=8 has x=0. Depth nine permits only x=0 or x=511, the latter outside the strip. Hence either charge one shallowest x=0 marker of depth d<5 and need only [512/2^d,w), or omit the first 16 cells. The remaining terms all come from labels outside the terminal set, and cannot use depth zero. At t=36 the only possible overlap through c=8 is x=255,c=8, outside all charged strips. A terminal label centered at the endpoint cannot meet the strips by these routes. The remaining task for t=36 is a complete-cover variant of the length lemma.

### Local Lean results

All 29 modules through Ranks passed a guarded, single-worker check. Peak RSS was 7.270 GiB rounded up. Run `LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh Uniform2754ChainCompactWindowMinimal` for one module. The per-attempt log is alias29_lean.jsonl. The common namespace is Triple.Repair.Length.

* Mass and Shift convert a covered strip to a lower bound on total marker length and implement the shifted positive expansion. Price and Plan give an inductive numerical receipt accepting sparse tables. Strip, Grant, Claim, Paid and Book provide the t≤35 one-grant reduction, under the local coordinate-rate hypotheses, with no independence premise across labels.
* Age and Profile bound cumulative counts of exceptional pre-spans, including the three older pins and the two possible prior direct appointments. Pin validates the named-marker exclusion through the early window. Earlier.py instantiates the sorted envelopes in integer arithmetic.
* Pivotal and Minimal prove existence, cardinality, positive domination and invariance outside a minimal choice. Minimal.joint connects the indicator directly to Guard and repaired. Prefix proves the t=35 reduction, including depth nine, assuming Late.visible on the excluded set.
* Trace.py checks a finite arithmetic trace for the simpler baseline mode −4. The more involved modes need larger tables, exact outer arithmetic and a complete assignment of repeated/exposed physical labels. A bound on one repair under a fixed nonnegative weight cannot simply be multiplied over several t. Every later selected witness must be included in the weight when peeling an earlier one.

## Best positive reduction so far

A direct witness is selected by PinWindow.winner when present. A vacant slot at t needs an actual repair. Use coordinates of firstFrame at t+1, identifying markers by depth c and horizontal index x. The interval of cells struck in [0,1024) by a marker is

    [(2x−1)2^(9−c), (2x+1)2^(9−c)) ∩ [0,1024).

By Repair.one each label has at most one marker at this t. By FrameOf.frontier, every cell outside these intervals is open. Apply Wave.vacancies ONCE to all uncovered cells of the interval [a,a+L) with h=10, width L, n=35−t remaining. This requires t≤35. In particular, for q=28 and n≤35 at most 94 cells in length 512 and 160 in length 768 are open. For t=36 the completeCover induction extends by one layer, with no open cells. The numbers for earlier q follow from the existing InteriorWave.window recurrence. The global vacancy budget avoids charging one entire 37-cell probe to every fine marker.

* A rightmost marker at depth zero (0,1) may be forced by a later off-center appointment. In this case pay the adjacent grant A for covering [0,512) by nonright markers. When not forced, pay for that label and multiply by A on the remaining labels. Do not charge the same forced grant twice.
* Without (0,1), all rightmost markers start at 768 or later. Ignore them entirely and require the nonright markers to cover [0,768) except for vacancies. This handles the known forced (1,2) example without charging its probability.
* An initial pin at j may donate (0,0) at t=j+1. Traffic.postPin isolates this case. A retained right pin also may have forced subsequent arrivals. These exceptions require their own accounting in the actual comparison.
* Stage one (Split.py) considers labels with next retained site E≥t+12 and preceding free span u. Truncate the endpoint at t+12, hence v=11−c. The entire range of nonright positions 0≤x<2^c is one segment of length 2^(11−v). SmallPinPrice.segmentPrice gives 1/floor(2^(u+v)/2049) for its event, under weight stability and u+v≥12. Clip at 1 for short spans. For u≤11 and u+v≤22 the denominator is 2^(u−c)−1. An owner analogue is needed when the route begins after the nominal pre-span. No summation over positions occurs. A price for a retained rightmost zero not covered by an appointment still needs its own stability proof.
* Split first on a depth-zero nonright witness. It pays one full half, leaving [512,768) in the 768 case. Otherwise split on a depth-one nonright witness. It leaves a full contiguous 256-cell subinterval in either the 512 or 768 case. Repeated depth-one witnesses can be allowed while covering this remaining interval. Ignore all restrictions on the positions of finer witnesses in the length estimate.
* Let F(n,m,c) bound cost with n unspent labels, necessary covered length m, and only depths d≥c. Let w_d=1024/2^d for d≥2. If m≤2n, waive the rest, so depth 9 is never priced. Otherwise choose a positive shift s≥2 with ns<m. For a successful set of witnesses the sum of (min(w_d,m)−s)₊ over labels is ≥m−ns. Therefore a positive bound is

      Σ_{d≥c} (min(w_d,m)−s)₊ rate(n,d) F(n−1,m−w_d,c) / (m−ns).

  Here rate(n,d) sums the largest n applicable prices at d. This is a nonnegative labelled expansion, valid without conditioning earlier resampling on the absence of markers. Minimize over s=2,4,8,... and cap at one. Also take the minimum with F(n,m,c+1)+rate(n,c) F(n−1,m−w_c,c), the positive split on existence of a depth-c witness. Split.py implements both and uses no negative event coefficient. Shifted branches carry an individual witness coefficient, which must be retained if this expansion is used recursively for different t.

## Conditional benchmarks

Run python3 -B Uniform2754ChainCompactWindowSplit.py. Columns compare one label of preceding span 9 and one of span 10 at each depth to the case u=11 everywhere. Remaining labels have u=11. These hypotheses are for the calibration only.

| q | adjacent A | ordinary including right0 | adjacent all u=11 | ordinary all u=11 |
|---:|---:|---:|---:|---:|
|14|11.75666|1.90419|8.32665|0.99926|
|20|23.15726|5.89452|16.49896|3.24903|
|24|36.98078|11.16988|26.01184|7.28620|
|28|65.60926|21.27765|46.34433|13.74055|

Window.py is a floating replay adapted from OutsideTripleAdjacentGuard and OutsideTripleWaveDirected. It preserves their first-slot special charges. The first argument to each pair sets the base fee on unserved tests from j+1 through j+9. The second sets the minimum adjacent grant on activations at j+2 through j+10. The edge price 919.506123395 remains fixed. Use the updated ceiling in the first paragraph, ignoring the historical printed room column. The replay alone does not prove the physical comparison or establish the special-slot allowance. Use OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B Uniform2754ChainCompactWindow.py 2,16 4,64 8,64.

| Base | Adjacent | Total μG | Central room μG | Stress room μG |
|---:|---:|---:|---:|---:|
|2|16|2501.061374|421.163943|172.186943|
|4|64|2909.389207|12.836110|−236.140890|
|8|64|3068.940388|−146.715071|−395.692071|

Stress.py 1 2 3 4 5 runs load-specific replays. Round q upward to a multiple of four and round both rates up to whole units, with minima 2 and 16. Case 1 uses only shifted witnesses without the split optimization, 2 uses disjoint outcomes including absence (incompatible with pure positive resampling), 3 is case 1 without early-span exceptions, 4 uses the optimized positive Split, 5 also inflates every d≥2 price 10%. The latter applies to marker prices only. It does not pay for fresh direct activations.

| Stress.py mode | Total μG | Central room μG | Stress room μG |
|---:|---:|---:|---:|
|1|3478.989063|−556.763746|−805.740746|
|2|2726.451190|195.774127|−53.202873|
|3|2972.025929|−49.800612|−298.777612|
|4|2755.595176|166.630141|−82.346859|
|5|2850.495101|71.730216|−177.246784|

## Overlaps and remaining comparisons

1. At E=t+10 a simultaneous later marker forces index x=0 by SmallPinGap.noFutureNine for c≤8. The analogous Used fact is needed. All such intervals nest in a single prefix. If no shallowest marker with c<5 was chosen, grant 16 cells once for the entire pool. Otherwise charge just the shallowest one at 1/(2^(u−2−c)−1), clipped at one. A future Used before t+10 excludes c≤8 in the covered window, and depth 9 only needs its unconditional two-cell waiver.
2. At E=t+11, take v=10−c and price 1/(2^(u−1−c)−1), clipped at 1. Every retained future marker or appointment can be at this exact E for at most one preceding repair t. A candidate way to handle arbitrary donor counts g is to certify a geometric envelope A_g ≤ A⋅α^g and bill α to each eligible future exposure. Each later selected marker with depth d≥2 could cause one such fee. Any such bill on direct appointments must apply only to first arrivals and be propagated through their positive history expansion.
3. Earlier retained label reuse is not automatically priced by the upper bound with a single span-9 and span-10 exception. For a legitimate physical row prove the count of shortened spans from retained contacts, old pins and previous repair witnesses, or use a larger per-depth sum. The preliminary estimates omit this proof. Short spans caused by earlier repair witnesses are an important reason to remove the earliest repair first and charge future marker prices conditionally.
4. Terminal constraints cut off the free suffix E at 44. Thus t=33,34,35,36 require separate handling. The actual interval coverage improves at those t, whereas segment prices weaken. Also handle owner exposure near the start, and the rightmost zero and initial forced coincidences. The reference replay assumes the existing comparison outside the nine-slot window, including the edge. No external allowance can be inferred yet.
5. A different sparse pilot, Prefix.py, assumes full positional prices for ordinary labels and fixed short suffixes for the rest. With four E=t+10 labels, one E=t+11 label and q=28, it projects 3.435 ordinary and 28.670 adjacent. This is useful for sensitivity only. Slots.py and Mass.py use disjoint donor outcomes and require conditional stability of absences. Replay.py assumes a flat per-position density factor and is diagnostic only. The positive Split.py route avoids that premise.


## Two follow-up diagnostics

Envelope.py 14 20 28 sweeps all counts h,g with h+g≤q for a prefix-only E=t+10 group and an E=t+11 group. Divide the result by α^g to estimate a candidate deferred charge, simultaneously multiplying the d≥2 marker prices by α. This is a sensitivity estimate, not a closed accounting, as direct activations still need charges and old pins are missing. At α=1.12 with u=11 everywhere, the worst q20 base is 5.323 and grant 40.079. Duplicating earlier u=9,10 exceptions in every group takes these to 20.364 and 71.181. Run with python3 -B -c 'from Uniform2754ChainCompactWindowEnvelope import envelope; print(envelope(20,1.12,1.,()))' for the first case. A blanket donor assumption would be expensive.

Pieces.py tests separating the next rightmost marker. Whenever (0,1) and (1,2) are both absent the nonright coverage requirement extends through [0,896). Further excluding (2,4) gives [0,960). With a current witness of depth c, split its two uncovered sides, using the product of the two positive expansions. Later markers of depth ≥c cannot reach both sides because the separating covered width is at least their entire length. Retain the minimum with the length estimate at every node. At q=14,20,28 the cut=4 charges for [0,896) are 0.326, 3.056, 14.295. For [0,960) they are 0.136, 1.154, 12.049. These are only the nonright residual prices. One still owes the cases where the rightmost marker at depth 1 or 2 appears, including a future repair at t+1 reusing the same endpoint as (1,2).

## Historical one-grant recommendation

Use actual load q in the nine tests, replacing the previous ordinary and adjacent estimates only for these tests. Retain the original exceptional slot flags. The all-load price is **2633.409996 μG**, leaving 288.815321 centrally and 39.838321 under stress, conditionally on the L≥11 model with two exceptional pre-spans. The alternate two-grant pilot yields 2604.520283 μG (317.705034 centrally and 68.728034 under stress). Its additional gain is only 28.890 μG, so try the one-grant proof first.

Reproduce using OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B Uniform2754ChainCompactWindowDirect.py -3 -2. Mode -3 is one grant, mode -2 is two. Mode 0 keeps the old 2,16 floors on two grants and gives 2634.438072. Modes 1 and 3 additionally group loads upward in fours, yielding 2717.061332 and 2743.058895 respectively. The grouped mode 2 resembles mode 1 with a 10% surcharge on d≥2 marker prices, reaching 2806.491963. The ungrouped estimates show the price of rounding up the load before the calculation.

Exact.py produces integer upper estimates with a scale of 2^52 throughout the nonright dynamic program. Upward ceilings to whole 1/1024 rates agree with the previous floating version at all 25 loads and both depth surcharges. The outer replay is still floating, and these are conditional schedules. Here is how the extra grant is modeled in the optional second variant. If (1,2) is present, require the 768-strip charge B. If it is absent as well as (0,1), require the 896-strip charge C. In the non-forced case add B times the aggregate price using L=9 and d=1. The (1,2) endpoint could also be used by a direct or center start two steps later, or be the next repair's (0,0). Inflate affected arrival and repair costs by 1+B to cover these possibilities. This remains a proposed history comparison. In particular, the complete analysis of prior pins, the terminal cut, special early repairs and the number of short suffixes has not been discharged.

The one-grant route can charge the shallow cases without any product across disjoint intervals. For a strip of width 768 and a nonright (0,0), the remaining [512,768) needs another depth-1 witness or a pure depth-2 length payment. All other (0,0) witnesses miss this strip. If no nonright depth-zero witness exists and a nonright depth-1 witness is present, it is either (1,0) or (1,1), leaving [256,512) or [0,256) respectively. This works for either starting width. With neither shallow witness, use the pure depth-2 length payment directly. Thus writing F(v,L) for the depth-2 price for v labels at threshold L−Wave.window(q,35−t,L), and r(v,c) for the pooled depth rate,

    K(v) = min(1, r(v,1) + F(v,256))
    A(n) ≤ F(n,512) + r(n,0) + r(n,1) K(n−1)
    B(n) ≤ F(n,768) + [r(n,0) + r(n,1)] K(n−1).

Exact.py with cut=4 can occasionally select the finer interval rule rather than the pure depth-2 cost. Use cut=2 to evaluate the simpler formulas above. In the optional finer rule the product for two disjoint remaining strips uses positive expansions, without any independence premise. A witness covering one strip cannot also touch the other because its full width is no greater than the paid separating interval. Repeated labels therefore have zero coefficient in the realized intersection by Repair.one. The surviving terms use coordinate-by-coordinate local upper bounds. This argument still awaits mechanization if the finer rule is chosen.
