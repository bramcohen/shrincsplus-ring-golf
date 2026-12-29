# State of the direct proof on 24 December

> **Walk update.** The historical Walk totals in this dated review have
> been superseded. The corrected terminal allowance with three paid small
> loads is 114.847216979 µG.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Paper results, unrefereed.** The next work is the concrete
service (item 2), then the reference comparison (3), then
replay and local charges (5 and 6). No full security claim
or integrated build follows from these notes.

## What is in place

* [Last walk](Uniform2754WorkerThreeLastWalk.md) closes the
  terminal arithmetic on the stated definitions. All 624
  stage prices sum to 103.713903664 µG against 117.578906.
  The older three small-load bounds also fit. Use §4 to replay
  and check the sum. [Warm](Uniform2754WorkerThreeWarm.md)
  still needs compatible witnesses and the repaired rate.
* [Early](Uniform2754WorkerThreeEarly.md) and
  [Guard](Uniform2754WorkerThreeGuard.md) give B ≤ 395,776,955
  and J ≤ 193,708,587 ticks with the other terms of
  [Deep](Uniform2754WorkerThreeDeep.md). The common selector,
  ordered schedule, grouping, reserve and terminal premises
  of Deep §§2–4 still have to be supplied.
* [Sampling](Uniform2754WorkerThreeSampling.md) gives the
  joint law and L = 𝔼 X for early dispatch. It supplies
  the first line of [Trace](Uniform2754WorkerThreeTrace.md)
  (12), with b₀ = 0. Service-specific observations, leaf
  labels or their replacement, and the second line remain open.
  [Dependencies](Uniform2754WorkerThreeDependencies.md)
  gives a conditional paper route to `Submission.Security`
  separate from the main theorem with `HasCoupling`.

## Next proof to write

Start with [Service](../../src/Uniform2754ImagesKeptCache.lean)
34–43 and [LocalMatches](../../src/Uniform2754ImagesKeptLazy.lean)
106–112. For **each** sk and context c, set h = table c.
Given a successful cached top v and a digest answer a picking p,
construct one oracle program `localRun sk v a p` independent of c.
It must spend at most `w.calls` and return exactly `w.retry` after
`retryOf`, for w defined there. Success must also produce the
real signature needed downstream. This predicate alone constrains
neither its bytes nor the key and check procedures.

First implement the owner visit as a sequence of queries.
Use [currentVisit](../../src/Uniform2754ImagesSearchCount.lean)
16–27, [billObserved](../../src/Uniform2754ImagesStateAgreement.lean)
14–38 and [tally](../../src/Uniform2754ImagesStateReceipt.lean)
16–26. Prove by induction that the next read, stop or retry
depends only on the current query transcript. Charge the
actual reads to the fixed, work and extra terms of
[searchAttempt](../../src/Uniform2754ImagesSearchAttempt.lean)
14–18. Include setup reads, cap exhaustion and repeated calls.
[readsBilled](../../src/Uniform2754ImagesMergeBill.lean) 30–34
bounds a list specified using the final outcome. One must still
show how to generate it online and relate its charge to this
particular visit.

Then compose with [firstStep](../../src/Uniform2754CallsSigner.lean)
32–34 and the three [upper steps](../../src/Uniform2754CallsHypertree.lean)
144–158, 197–207. On a failure match the **stage** and charge
the side cost. On success account for the final output.
`searchAttemptBound` compares two model bills. The new comparison
is from the procedure to the smaller bill. With that comparison
and `root_fee`, use `local_tail`,
[allCalls](../../src/Uniform2754FinalAllCalls21.lean) 38 and
[excludedMean and experimentBound](../../src/Uniform2754FinalEager21.lean)
60–70, 97 onwards. Check these at the actual candidate size,
rates and retry rules before using the reference transfer.

## Conditional prices in µG

The offset 958.914184783 plus terminal gives posted four
1062.628088447. With three 1870.230649 and other 2037.878258
(including 9.199), **4970.736995447 is the subtotal before
the truncation fee**. The applicable low price is
**4970.859995447** including 0.123 once. With the conditional
high rounded up to 569.156, the total 5540.015995447 leaves
225.170784553 under 5765.18678. See the
[updated cap check](Uniform2754WorkerThreeDependencies.md#updated-conditional-prices-at-the-original-caps).
All four bills must apply to the same assignment.

## Original twelve-item checklist

Preserved for tracking with item 10 corrected inline. The
arithmetic above adds the fee once. For item 11 the seven-load
pool also suffices under these conditional prices. Item 4 now
has a fixed dispatch example and explicit game inputs for the
sampling law.

> 1. Freeze the candidate parameters, cutoff, screen, child repair and retry, including failure outputs. Match parsing, support, counts, and all changed rates to this point.
> 2. C2/C12. Construct the exact Service. Prove Lazy.LocalMatches on every reachable key/context/pick, cached and optional retry branch, including call domination and validity.
> 3. Prove the reference experiment transfer on this service with the stated exclusions, shared coins and horizon. Check the original seven mask/failure laws at this rate, installed carry, alignment, draw law, usable and strong/weak weights.
> 4. C8. Instantiate Sampling’s early exterior, Dispatch at Q, strong specs and quiet input. Trace (6) and L = E X hold on paper for that choice. Verify §5 leaf-label agreement where used, or pay uncovered wins.
> 5. Prove the path comparison for signing AND verifier reads, first differences and agreeing wins, Late, retry, residual and one union. This is Trace (12) line 2. Bound b1 with the actual tier masses and premiums at every n.
> 6. Prove Trace (8),(9) for the actual charges. This needs hidden-class payments, disjoint groups, adaptivity, digest/tape alarms, timing and list-prefix induction to the meter cap.
> 7. C1 three. Bound actualThree, including physical coverage, paid fits, plain dates and the stopped restart, or a full substitute with the same bill.
> 8. C1 other. Bound totalResidual for late, complete, incomplete, their designated endpoints and D1 inputs on the same assignment. Include 9.199 once.
> 9. C3/C6 deep. Paper B and J available. Identify grouping, selector, reserve columns, 2433 ordered cells with O=6288259 with the same DeltaPriced/net schedule, and OneTerminal. These give TD ≤596802798. Supply generated bridges if using that route.
> 10. C4/C10 four. Paper terminal now ≤103.713903664. The direct offset path still needs compatible witnesses and afterNine under repaired Current. **Correction.** The 0.123 truncation fee is outside 958.914184783. Add it once to the posted four, giving 1062.751088447. The invoice variant instead needs Accepted.
> 11. Assemble high/four/three/other at one policy and verify primary and secondary caps, Fits room, room+gain≥0 and both schedules under the actual ten-load pool. Then combine (10),(12), the reference comparison and the direct security corollary.
> 12. C9. Actual submitted images, same-Q fixed-h program comparison, keygen, signing replies including failures, verification, pair freshness, calls, size or actual encoder/decoder and small-Q floor. Large Q is automatic. Direct path bypasses Evidence.

Separate formal work includes the warm rebuild and missing
imports, the generated deep certificates, verified numerical
evaluators and the salt builds where used. See the
[project checklist](../CHECKLIST.md) for the other certificate fields.
