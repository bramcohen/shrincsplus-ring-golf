# Which claims would finish the sampled proof?

> **Walk update.** The dependencies below use an earlier Walk allowance.
> Any total that uses those rows requires repricing.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Referee map, 24 December.** This is a paper argument with open inputs for
the 2,752 candidate. References to main use
`ee113a28c82b35999ca111387cd6ee0c3fd856c2`.
As in [Trace](Uniform2754WorkerThreeTrace.md), abbreviate
`Uniform2754Final` by `F/`, `Uniform2754TransportBottomDriver` by
`D/`, its `Outer` prefix by `O/`, and `Alias29Column` by `A/`.
Fix service, opponent and n = Q−2 in [1,2^127].

**Endpoint and status.** The direct route ends at
[Submission.Security](../../src/ShrincsGolf/Statements.lean) 55–58
by the [paper corollary below](#from-one-horizon-to-submission-security).
Its ideal bound at 3 ≤ Q < 2^127 is an open premise. On public
main at `ce68a3ff1`, [candidateIdealSecure](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ce68a3ff1c531d5a5128d00f267c5d8070f39fc7/src/Uniform2754FinalCandidateSecure.lean#L76-L96)
and [candidateSecurity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ce68a3ff1c531d5a5128d00f267c5d8070f39fc7/src/Uniform2754FinalCandidateSecure.lean#L111-L133)
use [HasCoupling](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ce68a3ff1c531d5a5128d00f267c5d8070f39fc7/src/Uniform2754FinalCandidateSecure.lean#L53-L73). The direct
argument replaces that input by an expectation bound. It still
requires a concrete Service, LocalMatches and the comparison to
the reference law. [Sampling](Uniform2754WorkerThreeSampling.md)
settles the first line of (12) in its setting. It supplies
neither an Execution nor the second line.

    Pr(win) ≤ Q·2^−127
       ⇐ L ≤ D(n) and the reference experiment comparison
       ⇐ Trace (10) + (12), including the budget for the actual weights.

L is the original-law mean of the refreshed win probability on
usable keys, with zero elsewhere. It is the same unnormalized mass
called Lwin in [Salt §7](Uniform2754WorkerThreeSalt.md) and
[Paid §6](Uniform2754WorkerThreePaid.md), with the same service,
opponent, horizon and refresh law. Write β = 1+2^−80 and
A = allowanceAt n.
Then D(n) = (Q·2^−127−2^−132)/β − 2^−160.
See [Threshold §1](Uniform2754WorkerThreeThreshold.md) and Trace §7.

| Required input | Reference declarations and work still needed | Price inputs |
|---|---|---|
| Reference experiment | Supply `Uniform2754ImagesKeptCache.Service` and `…Lazy.LocalMatches` (106–112) for every key, context and reachable pick. Bound calls and match the exact optional retry stage. Relate the submitted programs to `…Program.verify` (48–51), signing and keygen. `F/Eager21.experimentBound` (97–101) takes it and uses `F/AllCalls21.allCalls` through `excludedMean`. Specialize at `candidateRun`, `runDomain` and `seed128` as in `F/Run21.fundedRun21` (50–54, 99–100). `F/Fixed21.refreshedMean` (60–69) separately rewrites the placements. | None |
| Original failure law | With `fixedFailures` and `fixedForest` in `F/Fixed21` (79–81), apply `A/KeyLaws.laws` (40–43) to the original law, `lower k = pure k`, and identical failures. Use the resulting seven bounds in `Laws` for `MomentKeyMass.usableMass` and, for tier transfer, `Alias29ExternalRefined.strongRatio`. | None |
| Sampled law and tiers | [Sampling](Uniform2754WorkerThreeSampling.md) gives Trace (5)–(6) for the stated early dispatch. For another law construct Trace (5)–(7) with the full mask, counting law inside each class, independent starts, digest and tape. `O/MeterDispatch.exact_mask` (48–53) identifies the sets using the predicate equality `O/MeterStamp.seen_same`. Prove Trace (4) or bound the new weak mass. | None |
| Installed cover, Trace (12) | With Sampling, L = 𝔼 X. Prove 𝔼 X ≤ 𝔼(ℓ+H₊+I) + b₁ by actual replay, including verifier reads, first differences, agreeing wins, Late, retry and any residual. For `loss` and `premium` the reference comparison is `O/ServiceSignal.inclusive` (47–49) under `SignalEvents` and `Coupled` (`O/ServiceCopied`, 35). Use one union. | None |
| Local charges and meter | Apply `O/ServicePrice.charge` (69–71) on entire classes. Prove (8) on hidden partitions and (9) on list prefixes, including disjoint groups. `O/MeterIssue.wired` and `O/MeterPayable.capped` support `O/MeterEvaluation.eval_at` (42–49). `O/MeterStamp.tagged` transports alarms at permitted lengths. `O/MeterFlow.in_time` feeds `O/MeterEngine.posted_total`. Trace §5 uses timing directly, `D/LivePath.path`, `path_hash`, `path_other` and `path_sign` (23, 29, 46, 56) for the paths, `D/LiveMove.digest_move` for framed hash and signing in the new induction, and `D/Lists.averaged` for fixed lists. The ordinary step is proved in Trace. | None |
| Quote bound in (10) | Use the ten-load calculation below, with the relaxed secondary test when needed, or `Physical.fit`. `F/Schedule.strongSchedule` and `weakSchedule` at zero retry exponent bound the preselected quotes by A and 3A respectively. | `high`, `four`, `three`, `other` and caps |

**Which receipts survive?** See the [field map in Trace §1](Uniform2754WorkerThreeTrace.md#what-replaces-replay-receipts).
Keep the actual key, oracle and retained event in the comparison,
the correct joint law and the replay and timing obligations.
`F/Receipts21.Evidence` (47–64) factors those data via `hs, ho, hk`.
The direct route uses (12) in place of `paid`. It bypasses the
specific pins, per-key executions, slot types, classification and
`O/PhysicalReceipts.Receipts` (33–41) and its `transport` theorem (from 42).

**Which price theorem is used?** The direct D route bypasses `fundedRun21`,
`fundedGuide21` and `fundedResampled21` with their 5,765.18678
pool (caps 2731 and 4980), and `F/Forest.forestBound` with its route-specific pool.
For Trace (10), comparing the bodies of `D/Lists.posted` (45–46) and
`F/Schedule.quote` (26–28) identifies the former with `ofReal` of the
fixed quote. This reading takes `charge` in `Stopped.Reader` to be
`Stopped.charge` (`A/Stopped`, 26), explicitly qualified in `quote`. `A/Stopped.permitted` follows from the strong schedule or weak
length 2^40. `A/Stopped.posted_le` (35–37) gives infimum ≤ fixed.
Trace uses the fixed quote directly.

## The four price inputs

Use the proof of the price step in the [ten-load series](https://github.com/bramcohen/shrincsplus-ring-golf/tree/41f79ac4464155321c5a6dbed65ff9dc7b535cd0/src).
Take the hypotheses in `F/Run21ActualTen` 63–67. Each bill times 10^6
must fit its own µG budget. The figures below are **proposed upper
bounds**. They include the more expensive of the two warm estimates.

| Input | Bill | Budget in µG |
|---|---|---:|
| `high` | `largeBill (during deepRate)`, see [Deep §2](Uniform2754WorkerThreeDeep.md) | d1 = 1012.982 |
| `four` | `tableCost actualFour` | 958.920 + 117.578906 + 0.123 |
| `three` | `Triple.actualThree` | 1870.230649 |
| `other` | `Triple.totalResidual` | 376.549258 + 508.13 + 1199570944/2^20 + 9.199 |

Take fourPrice = warm + terminal and
lo = fourPrice + threePrice + residualPrice + 0.123.
The fee is in the first inequality on the retained bill and appears
once in lo. `F/Loads21.retained_exact` (13–14) identifies
`tableCost actualFour` with the sum of all 26 `retainedAt` terms
divided by 10^6. The [warm branch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofWarmTail.lean#L85-L89)
gives the required shape of bound at 958.920 if `dutyPrice E` fits
the terminal budget. `WarmTail.close` itself takes `Funded 9` at the
stated price, `Current`, `Due guide E` and the nineteen `Tight.Witness`
terms.

**The hypothesis `Current` is false at that revision.** In
[`ChainRimWarmIdle`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmIdle.lean#L23-L25)
take v = `.released 6 1 1 false`, u = 16 and flag = true.
By [`pairRate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryDrawPrecise.lean#L16-L19)
the two empty tickets use `Flex.basicWeight`. A released status
is not live, so [the assignment](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinFlexOrdinary.lean#L13-L14)
at M = 1 pays [`density`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinEndSimple.lean#L13).
Here 4·6+1+1 = 26, so 26+11 > 36.
[`endUnits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinEndRate.lean#L11-L14)
gives 8 and the left side is 8/2048.
[`Warm.units`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmCore.lean#L14-L19)
gives 4 since 6 ≤ 7 and the radius is 1. Thus
[`Warm.basicWeight`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmCore.lean#L58-L60)
on the right is 4/2048. Even the local age checks at 36 hold,
since 26+9 ≤ 36. The comparison fails for every u in this example.
The 958.920 entry is a budget assumption. Establishing that price
requires a different argument or a corrected interface and proof.
The [warm note](Uniform2754WorkerThreeWarm.md) gives the physical
argument for the corrected rate and identifies two public patches.
It also explains why the installed idle-owner quote fails.

In the series, `F/Board21Actual.combinedLedgerActual` (12–22) and the
two rewrites in `F/Run21ActualTen` (78–84) give the ordinary bound.
With `PairedLow.verified` and `high` this is
`ClosedHigh.Screened lo d1`. In the posted version `F/Run21Ten`
(60–67,76–83), `F/Board21.combinedLedger` uses `PhysicalSum.Ledger C`
and `tableCost (PhysicalSum.posted C 26)` instead. The price argument
here needs only the actual sum. The series also gives `tripleRows_actual`
in `Uniform2754LightTriplePrice` (25) and `residual_le` in
`Uniform2754LightResidualBridge` (18–24) for the other two row sums.

## Updated conditional prices at the original caps

For this calculation change the four and high estimates together.
Use the posted interface of [candidateIdealSecure](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ce68a3ff1c531d5a5128d00f267c5d8070f39fc7/src/Uniform2754FinalCandidateSecure.lean#L76-L85).
The [last walk](Uniform2754WorkerThreeLastWalk.md) gives
103.713903664 µG on the natural deck. Assume the compatible
offset witnesses, repaired `Current` and `afterNine` of
[Warm](Uniform2754WorkerThreeWarm.md), and all three remaining
bills on the same assignment. Use the same `three` and `other`
targets as in the table. Under the ordered, grouping, reserve,
selector and terminal premises in [Deep §§2–4](Uniform2754WorkerThreeDeep.md),
take d1 = 569.156, since 596,802,798 / 2^20 < 569.156.

    fourPrice = 958.914184783 + 103.713903664 = 1062.628088447
    lo = fourPrice + 1870.230649 + 2037.878258 + 0.123
       = 4970.859995447
    lo + d1 = 5540.015995447.

Here fourPrice bounds the posted cost at cut 26, in µG.
The truncation fee is external to this cost. The retained
bound is 1062.751088447 and already includes it. Likewise
2037.878258 includes 9.199.

The original limits now have margins 9.140004553 below 4980
and 225.170784553 below 5765.18678, with d1 ≤ 2731 as well.
Hence the original [seven-load price](../../src/Uniform2754ReplaySeven.lean)
37–40 suffices for the arithmetic. Use [fundedGuideGlobal21](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ce68a3ff1c531d5a5128d00f267c5d8070f39fc7/src/Uniform2754FinalGuideGlobal21.lean#L73-L78)
to construct the ledger for `netComputed choose` via
`netComputedLedger` and `netChecks`. In the proof of
[fundedGlobal21](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ce68a3ff1c531d5a5128d00f267c5d8070f39fc7/src/Uniform2754FinalGlobal21.lean#L57-L96) combine that ledger
with the four bounds via `combinedLedger`, `actual_split`,
`retained_exact` and `outsideSigned` to obtain `ready`. Then use
`replayFits Policy.route21 Policy.sevenPrice.1 ready cap2 cap1`. Its room plus gain is nonnegative since

    5765.18678 ≤ (19453.84271 − 13145.55862) · 138/151.

This only checks the cap arithmetic conditional on those inputs.
In particular it supplies no ordered schedule, three or residual
certificate or service. The next calculation records why the
coarser table above motivates the wider route.

## Why the low price can exceed 4,980

The original signatures of `ClosedHigh.screenedFits`, `ClosedHigh.replayFits`
and `F/Run21ActualTen` at the series revision above require lo ≤ 4980. At warm = 951.624
the table would give lo = 4977.434813. That warm figure is a forecast.
At warm = 958.920 the table gives **lo = 4984.730813**. Hence a direct
application of those signatures fails.

There is a shorter sufficient argument on paper. In the next paragraph
all source names have prefix `Uniform2754`. We use the three fields of
`ClosedHigh.Screened` (`Remaining`, 16) and `ClosedHigh.screenedFits`
(34). `Ledger2754.Screened` (`RaisedLedger`, 13) adds the field
`high`, and `Ledger2754.screenedFits` (32) takes that stronger input.
Given `ClosedHigh.Screened lo d1`,
`Remaining.screenedPrices` (21–32) in namespace `ClosedHigh` gives

    Prices 2787 (151/138 · lo) (151/138 · d1) 109.

Apply `Ledger.flexible` (51–64) with a = 277, b = 151/138 · lo − 3089,
c = 151/138 · d1 − 1136 and e = 23. Its two limits become

    277 + 151/138 · lo − 3089 ≤ 332225862 / 10^5,
    151/138 · d1 − 1136 + 23 ≤ 1876999989999 / 10^9.

The first holds up to **lo = 21163192239/3775000**, between 5606
and 5607. Thus lo ≤ 5000 is sufficient, leaving
2288192239/3450000 on the first inequality at 5000. The second follows
from d1 ≤ 2731. This gives exactly the `Fits` conclusion of
`Remaining.screenedFits` (34–42). In `ReplayLedger.replayFits` (9–24)
substitute this proof for `old` on line 17. Only `old.2` is used.
The first component follows from `screenedPrices` and the replay and
tail prices with no secondary limit. This proves the same conclusion
under the lo ≤ 5000 hypothesis.

The wider argument appears in
[`screenedFitsWide`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/214c10020dbbe474a374de2d7fe7ff48e4399ee9/src/Uniform2754ScreenedWide.lean#L12)
and [`replayFitsWide`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/214c10020dbbe474a374de2d7fe7ff48e4399ee9/src/Uniform2754ReplayWide.lean#L12).
The [actual-side caller](https://github.com/bramcohen/shrincsplus-ring-golf/blob/cf3eec4693519b60ed6456d29434e6b80c23a601/src/Uniform2754FinalRun21ActualTen.lean#L69-L86)
takes the wider limit and passes it to the latter lemma. This
identifies the declarations used by the paper calculation.
An integrated build of the calling chain is a separate check.

Use `Policy.route23` and `Policy.tenPrice.1` (series `ReplayVerified23`
29–30 and `ReplayTen` 20–23). As in `F/Global21Ten` (83,90–91), supply
the resulting `Fits room` and nonnegativity of room + gain to both
schedule lemmas. Indeed,

    room + gain = 19453.84271 − 12816.44148 − 151/138 · (lo + d1).

Thus lo + d1 ≤ 45798068487/7550000 suffices. The table gives
**5997.712813**, leaving **10306734977/151000000 > 68.256523**.

**For the coarser table this calculation needs the ten-load price.**
Using main’s `Policy.sevenPrice.1` (`ReplaySeven`, 37–40) instead gives

    (19453.84271 − 13145.55862) · 138/151 = 43527160221/7550000.

This pool falls short by **35111430343/151000000 ≈ 232.526029**
in units of lo + d1. Even the smaller warm estimate falls short by
34009734343/151000000 ≈ 225.230029. These are deficits for the stated
upper bounds. Check both direct prices, the two warm cases and each
secondary inequality with
[the exact arithmetic](scripts/Uniform2754WorkerThreeDependencies.py).
All four input estimates still require proof on one assignment.

## Alternative via the physical invoice

On main use `Uniform2754ChainPhysicalInvoiceBudget` (22–33,44–45),
`…Batched` (9–21) and `…Fit` (11–26). On one `exactRows` vector
`Prices` has six fields. `Physical.Inputs` has five bounds on
three, complete, gap, late and the 26 retained charges, the last
against warm + terminal + 0.123. `Prices.total` combines the six
fields with 0.123 and 9.199. Use a price vector with the intended
warm field. The `batchedTargets` on the cited main takes 951.624.

With `high` at hi ≤ 2732.58277 and p.total + hi ≤ 6237.8397285,
`Physical.fit` uses `physicalLow` and `Small.Panel.allPagesFit`
to return `⟨room, fit, ok⟩`. Pass fit and ok to the same schedule
lemmas as in `F/FixedLoss` 98–99. This route can use the retained
bound directly. It does not derive the posted `four` bound from it.

**Final check.** With total sampled mass ≤ 1 and
b₀+b₁ ≤ n·`F/Outer.perAction`, mWeak ≤ 33.252044 ppm suffices.
Tier-preserving subassignments inherit < 0.024063 ppm. See
Trace §§2,7 and its [exact script](scripts/Uniform2754WorkerThreeTrace.py).
The direct bridge uses no `Refined.blend`. The alternative
`F/FixedLoss.mixed_horizon_fixed` (29–52) calls it at line 44 and requires
the keywise pay bounds and bridge of Trace §7. The next corollary handles
the boundary horizons under explicit program premises.

## From one horizon to submission security

This is a sufficient **paper corollary** for the direct route.
It also gives a way to state the missing program comparison when
signature buffers have different sizes. Use the public definitions
at `50e50bc75`. Let M be `machinePrograms sub` for the intended
submission and J one fixed triple of ideal programs with the same public key,
secret key, message and hash types. Write M and J also for their
program evaluations at a fixed hash h. Each program returns an
optional output. Count calls as in [Contest](../../src/Alias29ColumnContest.lean) 382–430,
including repeated queries.

Assume the following three inputs.

1. For **every** ideal player and **every** 3≤Q<2^127 the ideal
   experiment satisfies the hypotheses leading to Trace (2), (10)
   and (12) on the same service, opponent, horizon and law.
   Thus its win probability within Q is at most Q·2^−127.
   Prices, laws, schedules and the service must belong to this J.
   The dispatch, game choices, replay and error estimates can
   depend on the player and Q. [Sampling](Uniform2754WorkerThreeSampling.md)
   supplies the first line of (12) in its setting.
2. On every machine win at least three calls are necessary.
   A sufficient test is that for every h,sk, successful key
   generation of pk and any successful machine verification at
   that pk, the two call counts sum to at least three.
3. At each h the two programs agree as described below, with
   ideal call counts at most the corresponding machine counts.

Then [Submission.Security](../../src/ShrincsGolf/Statements.lean)
55–58 holds.

### Program comparison

With equal sizes use [security_of_ideal_ge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ce68a3ff1c531d5a5128d00f267c5d8070f39fc7/src/Uniform2754FinalCandidateSecureMachine.lean#L86-L108)
at Q ≥ 3. Its ideal premise quantifies over all players and
all such horizons. Input 1 and the trivial large-Q bound give
that premise. Supply the output equality and call inequality
there. The older [security_of_ideal](../../src/Alias29ColumnContest.lean)
563–580 takes full `IdealSecure`, including small Q. For the
comparison at a single Q one can also use its proof via
`counted_event_le`, `budget_dom` and `game_dom`.

The following more general comparison with encoders and decoders
is **paper only**. Use two fixed public maps at each public key pk and
message m. A map `enc` sends a machine signature to an ideal
signature. A map `dec` sends an optional ideal signing reply to
an optional machine reply. Require `dec(none)=none`. The maps
use no oracle calls. Write subscripts only where necessary.

* Key generation agrees on its optional output. The ideal
  call count is no larger on machine success.
* At the same sk and each message m, the two signing replies
  satisfy `M.sign = dec(J.sign)`, with the ideal call count no
  larger. Use the pk just generated. Include failures.
* For every machine signature b accepted at pk,m, the ideal
  verifier accepts enc(b) at pk,m using no more calls, and
  dec(some enc(b)) = some b. This last identity is needed only
  on the stated accepting inputs.

These conditions are universal in h,sk and the indicated
inputs. The identical-size special case follows by the
identity maps. In particular no injection of all long signing
outputs into a shorter buffer is required.

**Proof of comparison.** Given a machine player, make an ideal
player that runs it, forwarding its coin and hash queries.
For a signing request forward m once and return the decoded
reply. On its final output preserve absence or return the
same message with signature enc(b). This defines an ideal player
by the query and continuation rules of
[Adversary](../../src/ShrincsGolf/Security.lean) 26–43. The
translation uses only public inputs and the answers provided
to the ideal player.

At fixed h take the same key and the same coins. After
successful machine key generation both players see the same
pk. Induct on the interaction. At a coin or hash request
the queries and replies agree. At a signing request the
decoded reply agrees by hypothesis. Thus the next player
state agrees in each case and the ideal call count stays
no larger. The ideal log has the same messages in order and
the machine log is its entrywise decoding, failures included.
This uses [signingOracle and interact](../../src/Alias29ColumnContest.lean) 52–60.

On a machine win the length test therefore holds on the ideal
side. If the ideal log contained (m,enc(b)), the corresponding
decoded entry would be (m,b), contradicting machine freshness.
This is the pair test in [SigningLog](../../src/ShrincsGolf/Security.lean)
61–70. The ideal final verification succeeds within the machine
cost. These facts give the desired event inclusion for
[checkForgery and game](../../src/Alias29ColumnContest.lean) 62–74. Equivalently, on the
two computations with fixed h and shared coins the machine
win indicator at cutoff Q is bounded by the ideal one. A
failed machine key generation, missing output or rejected
verification has zero indicator and needs no comparison of
the remaining costs. Take expectations at each h and apply
[counted_event_le](../../src/Alias29ColumnContest.lean) 364–371 to the two whole games.
Together with [machine_experiment](../../src/Alias29ColumnContest.lean) 120–122 this
bounds the submitted experiment at Q by the ideal experiment
at the **same** Q.

### Endpoints

Fix any machine player and integer Q≥1. For 3≤Q<2^127 use
the comparison and input 1, with n=Q−2. Apply
[normalize](../../src/Alias29ColumnSecurity.lean) 48–53 to put the bound in the units
of the submission. For Q≥2^127 the target is at least one.
For Q=1,2 use input 2. Under its sufficient test, every winning
path at fixed h pays for both successful programs and every
other count is nonnegative. Hence the event has probability
zero at fixed h and [counted_event_bound](../../src/Alias29ColumnContest.lean) 373–378
gives zero in the experiment. A simpler sufficient premise
is a uniform floor of three on machine key generation alone,
by [security_below_keygen_of](../../src/Alias29ColumnContest.lean) 582–600 applied to M.
Neither small case needs a lower bound on ideal key generation.
This proves the universal statement.

### What must still be instantiated

[Kept.size](../../src/Uniform2754ImagesKeptBytes.lean) 10–12 is 2,754, and
[programs](../../src/Uniform2754ImagesKeptProgram.lean) 48–55 has that size.
A change of signature size requires an actual comparison or a
matching ideal service and proof at the new size. Padding alone
proves none of the signing or verification conditions. A change
of scan parameters also requires checking the laws, constants
and replay for the chosen service. This corollary constructs
no code images, service, maps, call floor or `LocalMatches`
witness. It bypasses the specific `F/Messages21` receipts under
input 1. Calling that theorem would still require its receipts.

For a finite check of the freshness implication,
[the script](scripts/Uniform2754WorkerThreeDependencies.py)
uses two messages, two machine signatures, three ideal
signatures and the failure reply. It tests every decoder,
every proposed encoding of a final signature satisfying the
stated inverse condition, and all logs of length at most three.
It checks both lifetime counting and preservation of freshness
on the translated final output.
