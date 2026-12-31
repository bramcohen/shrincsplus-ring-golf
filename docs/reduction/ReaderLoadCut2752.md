# Remove legacy load evaluations from the 2,752 proof

**Trade LC, spend 0 μG.** Omit the 106 Uniform2754Load modules
from the candidate proof. Keep the old results on the development
branch. The named S sources total 887283 B and the observed worker
CPU sums to 24824.38 s. After the 5.76 s per-file launch discount
the modeled incremental saving is **24213.82 CPU s**, or 12106.91 s
at ideal two-core occupancy. Allow 65536 B for overlap with scope,
bundling and replacement scaffolding, leaving 821747 B before any
other portfolio already removing this family. Medium integration
risk, low mathematical risk if the new supplier statements are
used. No credit for any additional old wrappers. No new price or
relaxation of any security bound. Check the selection by queue
before counting it as achieved.

## Replacement term

At 445934e31 use SecurityBands2752, in its namespace and opens,
with the same rank slices and KeygenFloor.hkg. The relevant
statement for an external supplier is

```lean
theorem close_without_old_forecast
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (Reader2752 a Q))
    (low : 10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375)
    (high : 10^6 * largeBill coreHeavy ≤ 71358/100) :
    images2752.Security
```

Apply images2752_security_of_bills to
`fun a Q lo hi => Classical.choice (reader a Q lo hi)`, low and
high. The supplied reader contains the physical comparison. Neither
its construction nor the two numerical hypotheses may be discharged
by assuming any obsolete load theorem. In particular use the
Strong2754P rankStep route, the current product proof and the
two price certificates of RootWitness2752. The replay certificate
in the old Strong2754 funded forecast is not a fourth input.
Uniform2752FinalPPinnedBounds explicitly distinguishes its scale
5713/4002 from the old Ledger2754.joint at 4379/4002. The only
textual occurrence of the latter in that file is in documentation.
Retain any actual policies and prices required by the live P proof.

## Declaration selection

The following is a proposed cut at theorem boundaries. Removing
a theorem entails dropping its corresponding axiom print. Keep
axiom reports for all retained results. Keep the surrounding shared
definitions, equations, namespaces and section boundaries.
All abbreviated file names below take prefix Uniform2754.

1. Remove Load15 through Load21 and the five ReplayVerified files
   for 15,16,19,20,21. Their external conclusions are checkedSizes,
   checkedValues and route with the corresponding suffixes. Leave
   the general replay theorem taking replayOK alone. The 15,20,21
   chain terminates at Policy.route21. The alternatives route16
   and route19 have no other observed caller.
2. Remove the old funding corollaries from FinalJoined21 (funded21)
   and FinalDirect21 (fundedOccurrence21). The former reaches
   fundedSlips21 and then fundedCalibrated21, fundedDispatch21,
   fundedNet21 and fundedPhysicalNet21. The last two continuations
   to check are fundedProgram21 from Dispatch and fundedReviewed21
   from PhysicalNet. The latter Direct proof reaches fundedRows21.
   Omit just these old funding theorems in the respective Final
   files. For example keep outsideFour, outside_size and outside_bound
   from FinalRows21 and the generic program definitions in FinalProgram21.
3. A separate entry for 17 and 18 is Certified, including
   checkedMixed, checkedPrices and protectedHalf. Remove those
   evaluated proofs. Keep the type Certified and the parameterized
   mixed theorem in their defining modules. In Ledger retain charge,
   Prices, regularCost, heavyCost, Fits and mono. Omit joint,
   forecast, flexible, half, fallback. Omit HeaderLedger.forecastRoom
   and PairedLowSix.directLedger, retaining the rest, in particular
   certifyLater. The unrelated FlowDirect.directLedger stays.
4. The second 17 and 18 entry is ReplayThree.threeOK. Remove
   threeOK, fourOK and fiveOK in ReplayThree/Four/Five. Preserve
   their Boolean selectors and price facts as needed. In ReplaySeven
   both extension proofs take the previous replayOK explicitly.
   The other observed theorem consumers of threeOK or fourOK are
   ReplayForecast.threePooled (and threeThreshold), FinalBudget's
   three_loads and FinalRoutes' Route.funded. Drop those and
   funded_execution, keeping Route itself. Drop fundedAverage
   from FinalAll, postedFundedGame from FinalPostedMixed and
   forestBound from FinalForest. Keep the generic allBudgets
   and postedCombined.

If an old conditional wrapper is useful, abstract the exact proof
it used. For example in the scope of ReplayThree use

```lean
theorem threeOK_given
    (h17 : SizeBundle 17) (v17 : Values 16)
    (h18 : SizeBundle 18) (v18 : Values 17)
    (s19 : SizeBundle 19) (v19 : rowOK 18) : replayOK three
```

Use the same three cases as threeOK with h17,v17,h18,v18
substituted for the four evaluated constants. For indices 16
and 17 apply the corresponding bundle and eliminate the three
widths as there. At 18 use s19 and v19. This abstraction must
terminate before reaching the closed submission. It does not
discharge any new hypothesis. If 17 and 18 really are needed,
retain both whole and take just steps 1–2. That alternative
removes 78 modules, 634485 B gross and 17365.49 CPU s after
startup adjustment. It is included in LC, never additive.

## Reproduction and limits

Run python3 -I -B docs/reduction/scripts/ReaderLoadCut2752.py with
ResourceLedger S sizes.tsv and w22 observed.tsv. The sorted 106
normalized timing rows have SHA256
`3fb95cc44471e306cae298a745eaa6447fc317dfe88dfdbaea5c6fe602ebae9b`.
Observed is the minimum successful CPU per matching cae8a714ff
blob before redirects across the historical sample, not an elapsed
measurement of a combined build.

|Load|Files|S bytes|CPU s|
|---:|---:|---:|---:|
|15|18|127554|3114.20|
|16|14|126369|3227.90|
|17|14|126389|3498.37|
|18|14|126409|3511.24|
|19|14|126433|3563.24|
|20|14|126451|3895.82|
|21|18|127678|4013.61|

The script screens theorem names in 8420 of 8639 public S source
names, 8379 with matching size. It does not check dependencies,
resolution, generated files, private sources or source identity
by size. In particular a missing name in this scan is not a Lean
proof of independence. The decisive test is a queue build of the
retained declarations without the evaluated constants. Check
SecurityBands, the live low, high, Product and reader suppliers,
then the final term and axiom reports. Do not replace any evaluation
by an unverified literal, assume an old price, or count this
saving twice against a separate load speedup.

## Exact selection and validation roots

All names in the following two lists take the literal prefix
Uniform2754. For S, omit these **120 complete modules** (brace
alternatives denote Cartesian products).

```text
Load{15,16,17,18,19,20,21}{A,Defs,Join,Sizes,Stage1,Stage2,Stage3,Stage4,Stage5,Stage6,Stage7,Stage8,Stage9,Stage10}
Load{15,21}Stage1{LL,LR,RL,RR}
Certified
ReplayVerified{15,16,19,20,21}
Final{Joined21,Direct21,Slips21,Calibrated21,Dispatch21,Reviewed21,Forest}
ReplayForecast
```

For the mixed files the following inclusive line ranges refer
to the unmodified sources at cae8a714ff, identical at 445934e31.
Apply them before any header rewiring. Preserve all other
declarations. If another file still uses the previous module
boundary, a forwarding module with the shared prerequisites
and no removed declarations is equivalent for this test.

|Module|Omit lines|Retained example|
|---|---|---|
|FinalNetBudget21|54–95, 97|noExtra|
|FinalPhysicalNet21|92–117, 119|mean_gap_le|
|FinalProgram21|54–99|programLoss|
|FinalRows21|25–90|outside_bound|
|Ledger|29–81|mono|
|HeaderLedger|58–62, 65|ledgerFunded|
|PairedLowSix|39–48, 50|certifyLater|
|ReplayThree|11–22, 29|threePrice|
|ReplayFour|11–18, 25|fourPrice|
|ReplayFive|11–19, 26|fivePrice|
|FinalBudget|44–52, 54|two_loads|
|FinalRoutes|28–59|Route|
|FinalAll|26–48, 62|allBudgets|
|FinalPostedMixed|47–62|postedCombined|

For the queue test start with the security roots below. These
are the fully named modules without an implicit prefix.

* SecurityClose2752, Alias29.U2752.images2752_security and
  images2752_complete. The first has four inputs R, hM1, hH1,
  hkg. Preserve the input types, instance and axiom output.
* SecurityBands2752, images2752_security_of_bills and
  images2752_security_of_bands. Check Uniform2752KeygenPrefix
  KeygenFloor.hkg and LowBalance2752 images2752_low_bill_of_bands.
* Uniform2752FinalPProductRootCostV5N, Strong2754P.Narrow.security_images2752_rankStep.
  Uniform2752FinalPProductRankSlicesAll, RankCert.fullSlicesHold,
  rankStepHoldsNarrow_fact and SecurityInputsNarrow.security_inputs_certified.
  Keep the actual product and rank proof, including sharedEBank.
* Uniform2752ReaderPhysical, ReaderCharge.physicalReader, which
  RootWitness uses, and Uniform2752ReaderLogAssembly, the separate
  ReaderCharge.Log.physicalReader. Include the active reader supplier
  roots on the integration branch.
* Uniform2752LargeDirect, LargePort.heavy_of_pointwise as a smoke
  test, and the actual revised large_rows supplier. Check the
  retained, joint and late proof roots used by the chosen low
  supplier. A successful build of a theorem taking R, hM1 or hH1
  as an argument cannot establish independence of its argument
  producer. Finally test the closed theorem when available.

Preserve exact retained statements and compare axiom lists. A
missing shared definition after a whole-module cut calls for
restoring its defining source or its visibility, not restoring a
legacy estimate by assumption.

## Correction for unqualified flexible and pooled in S

The preceding list alone is insufficient. In particular the proof
of screenedFits in both RaisedLedger and Remaining uses
`apply flexible` inside Ledger2754. This also invalidates
the proposed retention of two_loads. Replace the FinalBudget row by
**36–54** (retain screen). Additionally omit these four complete
Uniform2754 modules in S

```text
TightLedger ReplayLedger FinalPooled FinalExact
```

and add these six mixed ranges at cae8a714ff.

|Module|Omit lines|Retained example|
|---|---|---|
|RaisedLedger|32–76|screenedPrices|
|Remaining|34–87|screenedPrices|
|Limited|49–66|outstanding|
|RetainedLedger|26–45|through21|
|ChainBinsLedger|25–49, 51|charges|
|ChainBinsBlend|97–103, 106|costLe|

This gives 124 complete modules and 20 mixed files. The paths
are screenedFits to combinedScreened and its totals, and
screenedFits to replayFits in ClosedHigh and ChainBins. The
latter two feed pooledDetailed and pooled respectively, then
fundedDetailed and pooledMemo. Keep the unrelated PairedHighPrice
replayFits and OrdinaryGapLimits forecast26. A development tree
with extra modules outside S should also avoid FinalFitRoute21
which explicitly uses Policy.route21. No change in claimed savings
or required supplier checks. This remains a lexical screen until
the queue validates the roots.

## Reproducible selector manifest

Run `python3 -I -B docs/reduction/scripts/ReaderLoadSelectors2752.py`
from the repository root. Standard output is tab-separated module
name, inclusive omitted lines (star for an entire file), source
blob ID, omitted bytes. SHA256 of the 144 rows is
`fd6cd2d6b63dbb4b59a4987bfd167752de4aaea9295e44a77742073673cc56e4`.
All 144 blobs at cae8a714ff match those on main at
339386afd172a8757d2d44c12a1465f0d8a734ff. The projected S byte
counts differ from this snapshot for Limited, RaisedLedger,
Remaining, RetainedLedger and TightLedger. Rebase those selectors
if applying to the projection. The 106 Load modules cost 887283 B,
the other whole files 41658 B and the mixed ranges 27072 B on
this snapshot. The latter two remain uncredited.

For the requested deletion-only experiment, branch
bramcohen/astra-w21-load commit
367d667b8b047478f79de0f8c04e31b490b51f4c applies **only** the
124 stars and removes their lakefile entries on the above main.
The 20 mixed files are unchanged in that experiment. An unresolved
module reference in this experiment would not refute declaration
separation. A retained theorem actually using a removed proof
requires further work.
