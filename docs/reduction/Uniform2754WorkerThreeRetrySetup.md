# Paying for setup on both key events

**Paper proof, unrefereed. Item 17d.** Fix a secret key and
a [keygen plan](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Keygen2752.lean) d. On the very table
used to sign, let T be the compression count of `d.tree sk`
and let G mean that this tree returns a value. Under the
[retry hypotheses](Uniform2754WorkerThreeRetry.md), the
following two bounds suffice for the signing moment.

| Event | Work to dominate | Upper bound in blocks |
|---|---|---:|
| G | Signing entry plus the reserve for exhaustion | T + 4 |
| Complement of G | **All** signing work, including any exit | T + 3,349,736 |

On G we separately charge each visit, including the last.
On its complement no further charge can be added to the
second row. The same setup argument pays for both rows. It
requires the keygen moment and comparison with the same tree
on each table. It gives no claim about how a specific machine
handles a tree failure.

## 1. The key test and its cost

Use [`Plan.lost`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752TopKey.lean), which maps
`Option.isNone` over `d.tree sk`. Its true event is the
complement of G. Key generation can still finish using the
fallback. Mapping the result leaves the
[finite footprint](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Alias29ColumnContest.lean) unchanged.
At a leaf both footprints are empty. At a query both insert
that query into the union of the footprints of all the
answer continuations, to which induction applies.

The same fact holds for the counter program `blockCount`
by [`footprint_blockCount`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/KeygenTreeMoment.lean).
Started at zero its value is T by `eval_blockCount`. This
includes all repeated calls and the actual block lengths of
the queries. Thus [agreement on the footprint](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/HonestQueryExtension.lean)
preserves both G and T.

Use the [`GateCore`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752GateAvg.lean) conditions
for this key test. Its footprint avoids the message family and
its coordinates in the finite table are protected from the
start. The fixed default supplies the other coordinates.
Consequently hiding the message family, restoring any tape,
or changing any unprotected coordinate preserves **both**
the branch and the proposed setup charge. No enlargement of
the protected region is needed for the counter.

For the literal [paid prefix interface](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/PaidSignPrefix.lean)
take D to be [`queries`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/PaidSignAverage.lean) at this
key and test. It includes the signing footprint, the joint
footprint and the salt pool for each message. The joint
program first runs the test, so its footprint includes the
test footprint, by induction on the first program in a bind.
In particular D covers the tree. Use the local paid laws on
this D. The domain of the separate exhaustion argument can
be [`signDomain`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752GiveUpSigning.lean).
Bounds for a model that depends on the domain must be supplied
on the domain where it is used. For a common cost table one
may also lift a count by restriction from a smaller table
covering the actual run. Its mean is unchanged by
`restriction_average`, and the actual run result is unchanged
by `eval_on_footprint`. This last observation does not identify
two models that inspect different sets of answers.

## 2. A single initial price

Write z=2^(16/3744996), y=2^(16/395263) and
v=z^3349732=`value2752`. On G use setup T+4 and initial
continuation v. On the other branch use setup T+3349736
and continuation one. In either case the initial price is

    z^(T+4) v = z^(T+3349736).                                (1)

The [keygen comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/KeygenTreeMoment.lean)
`Local.moment_eq` gives E[y^(T+3)]≤2^16 from the keygen
budget and the local path with its cycle bound. Equivalently
the tree alone has allowance y^395260. The three extra
blocks include finalization on **both** tree outcomes.
With t=395263/3744996,

    z^(T+3349736) = (y^(T+3))^t (2^16)^(1−t)
                   ≤ t y^(T+3) + (1−t) 2^16.

Average to get at most 2^16. This is
[`initial_of_tree`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/PaidRetry2752.lean) applied to
the comparison setup T+4. The comparison setup is allowed
to vary with the table. Using the constant `Tariff.setup`
field alone would require the more restrictive uniform
comparison in [`initial_field`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752PaidFacts2Ends.lean).

An immediate application is the [two-event count](Uniform2754WorkerThreeRetry.md#5-the-initial-weight-and-the-two-key-events).
On G take T+4 plus the blocks of the paid loop. Else take
T+3349736. Under the stated domination hypotheses this count
covers the actual signer. The weighted estimate on G and
the explicit price on its complement add to at most the
expectation in (1). This supplies the moment of
[`AverageSign`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/SignAverageMoment.lean) directly.

For a more general count L on the complement, one may replace
the second row by the weaker sufficient inequality

    E[1_{¬G} z^L] ≤ E[1_{¬G} z^(T+3349736)],

averaging also over messages at this key. This allows
correlation between T and L. The construction below uses
the pointwise domination in the table for its local paths.

## 3. Supplying Start for every table

The good-event weight by itself cannot give the all-table
`Start` of [`PrefixEvidence`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/PaidSignPrefix.lean).
Here is a construction for that interface. Use the disjoint
sum of the usual (history,tape) states and one extra state E.
For each outside hash, evaluate the test and T on that hash.
Choose setup as in §2. On G start at the tagged empty history
and zero tape. Otherwise start at E.

* On a history state use the [paid visit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752PaidBridge.lean)
  and its charge, tagging each continuing successor. Changing
  setup leaves every step unchanged. Use the usual history
  value and the good-event readiness and free relation of
  [Resampling](Uniform2754WorkerThreeStationary.md).
* At E set the value to one at all counters and the visit
  to issue with zero charge. Take readiness to mean ¬G and
  take the free relation to be equality of tables. Thus the
  terminal and one-step inequalities hold with equality and
  there is no continuing move from E.

Every table is ready at its own start. At a good start every
permitted change preserves G and T by §1, hence preserves
both start and setup. At E this is immediate. This proves
`Start`. For `Bound`, at each fixed history state a prefix
weight vanishes off G. The proof of the history bound is
therefore exactly [the weighted induction](Uniform2754WorkerThreeRetry.md#4-induction-for-the-moment)
with tags added. In particular later redraws preserve the
tag, decision and charge. The E case was checked above.
The `initial` field follows from (1).

The [machine paths](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/PaidSignPaths.lean) remain a separate
field. On G supply the actual entry, exit and visit segments
with the first row's allowance and the same registers. Extend
the machine readiness predicate by false at E. The tagging
then carries the whole path proof unchanged.

On ¬G it suffices to give one closed `Piece` from entry
within the second row's allowance. For example, a finished
execution with that compression bound gives this piece by
[`FixedSegment.of_finished`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/VerificationFixedHash.lean)
and weakening. Use that allowance as `pre`, set `finish`
to zero and take machine readiness identically false.
The postcondition at the end of the entry segment is then
impossible. The closed piece supplies it, since no continuing
state is reached. Formally one changes the impossible post
by induction on the segment, with the `next` case impossible.
Both fields of `Attempts` are vacuous. The dummy issue at E
is never executed by this path. It makes no claim about
whether a signature was produced or accepted.

This gives all fields of the paid interface conditional on the
indicated paths. A compression bound on a possibly unfinished
prefix suffices for the direct count of §2. To use the closed
piece argument one must also justify closure. Success of
verification and termination retain their own obligations.

## 4. How much loss from earlier visits can be charged

The relevant damage on the direct route is the extra retry
mass at a fixed ready prefix. Here is a sufficient test that
also covers nonuniform effects of retained answers. It is
conditional on the local comparison for those answers.

Let j be the number of earlier failures, A the event that
selection succeeds and U the event of a selection with a
previously used suffix. Thus U⊆A. Use the same joint draw
as in [the retry estimate](Uniform2754WorkerThreeRetry.md#1-which-average-is-required).
Put S=`sumShare`. Suppose on A∖U the part of the retry
event covered by the fresh row comparison has mass at most
S·Pr(A∖U). Let Δ bound the remaining retry mass on A∖U.
A retry on U may be certain. Since no skip can retry,

    Pr(retry) ≤ S·Pr(A) + (1−S)·Pr(U) + Δ
              ≤ S·acceptance + j·reuse + Δ.                  (2)

The second inequality uses the union bound of
[`reuse_le`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752DigestRates.lean) **before**
rounding the common suffix probability. Each failed entry
contributes at most [`reuse`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752DigestCensus.lean)
by the suffix count. This uses the whole selected mass on
reused suffixes just once.

For example, the hypotheses of [`fresh_of_scan`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752FreshScan.lean)
supply the fresh row comparison with Δ=0, by
[`Visit.le`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/FreshRetryRows.lean) and averaging over the
selected unused words. The four scan hypotheses include a
row cover with the retained answers held fixed. The position
test [`footAvoidsScan_of_apart`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752FreshScanRank.lean)
supplies only one of them given `FootStops` and `ScanApart`.
The selector alone cannot show that the scan addresses are
fresh.

There is also a small explicit allowance for Δ. It suffices that

    Δ ≤ (4578 + 9410 j) / 10^21.

Indeed, in units of 10^−21, the integer parts of
(1320465/10^11−acceptance) S and 683/10^16−reuse are
4578 and 9410. Thus (2) is at most
[`FreshRetry.ceiling`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/FreshRetry2752.lean). This
allowance applies to **joint** mass at a fixed ready point,
before dividing by any selection probability. The bound on Δ
for an actual scan is a separate input.

## 5. The issue price with three possible widths

Here is a sufficient condition for the issue part of the
[three price inequalities](Uniform2754WorkerThreeRetry.md#3-paying-for-the-same-draw).
The key is to add selected mass over widths before paying for
the difference between selected and issued mass.

Write p=Pr(A), q=Pr(issue) on the joint draw. Then p≥f
and p−q≤c for the appropriate history row. For either row
f≤(f−c)z, so

    p ≤ (p−c) z ≤ q z.                                        (3)

For the first inequality add p−f to both sides of the test
for f and use z≥1. This is the one-block allowance in
[`selection_history`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/OwnerIssueGate.lean). Membership
in A is determined by the digest even though issuance can
depend on the repaint, by the [frame comparison](Uniform2754WorkerThreeStationary.md#4-a-common-frame-for-rates-and-prices).
Thus the conclusion of [`joint_selection`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/OwnerIssueFrame.lean)
also follows using the averaged job and good-event address
rules.

Partition A by width u. Denote its parts by A_u. On this
same space let B be the non-offer blocks to charge on issue
and P the blocks beyond one traversal. Assume the
[product comparison](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/OwnerMenuBlocks.lean) on each
nonempty part. Concretely, the selected draw on that part
admits the product representation in `weighted_blocks`
with the owner sample for u and the three lower samples,
their size parameters at least 2^119 and the stated demand
bounds. The prior P is determined by the retained product
coordinate. On issues B is at most P plus the traversal
blocks. The demand counters may be set to zero on other
draws. Assume also

    E[1_{A_u} z^P] ≤ Pr(A_u) z^J(u).

It suffices here to bound P by J(u) on A_u. Use the
[owner estimates](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/OwnerMenuBound.lean) and the
[weighted traversal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/OwnerMenuWeighted.lean).
The three lower trees contribute an exponent of 236675
and their other blocks at most
570411+917683+570411+2976+4096=2065577.

| Width | Owner b(u) | Traversal D(u)=b(u)+2302252 | J(u) |
|---:|---:|---:|---:|
| 16 | 55,834 | 2,358,086 | 662,918 |
| 32 | 58,922 | 2,361,174 | 659,830 |
| 64 | 71,338 | 2,373,590 | 647,414 |

Within each part use weight z^P. It is stable under replacing
the four samples. Dominate the issue contribution by including
the other selected draws with nonnegative price, and restore
the mass of the part after using the product estimate. Empty
parts contribute zero. This yields

    E[1_issue z^B] ≤ Σ_u z^D(u) E[1_{A_u} z^P]
                   ≤ p z^3021004 ≤ q z^3021005.

This uses the weighted part of [`strict_issue`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/OwnerIssuePrice.lean)
with the history allowance. The older constant-continuation
test in `StrictRoom` has a different limit. Equation (3)
was used only after summing. One width could contain only
retries, in which case applying (3) inside it would fail.

Finally use the four [`Factor` inequalities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/IssuedOfferPrices.lean)
on this issue event with the cumulative cost as prior at
each step. They telescope to the factor `strictOffers`.
The four `ScanLaw` hypotheses are sufficient for those
inequalities. This gives the desired issue quote if the
resulting cumulative cost covers the charge on issues.
The one-block skip and 2,500,000-block retry quotes still
need their own checks. All three are conditional averages
on the joint draw. A trace-dependent tariff also needs
agreement on that charge in the frame comparison and
preservation on continuing paths.

## 6. Counting the shared event once

For `Plan.lost_bound` supply the finite table, a
[draw at every top site](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752TopScan.lean) and
the implication that an empty tree yields
[`EmptyRoot`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752TopKey.lean). A maximum-index
underfilled vertex then has full children and too few
retained matches. The resulting key-event bound is
717/2^142, charged once across all 2^256 messages. The
implication and the draws are genuine inputs.

There are two alternatives in
[`FailureEvidence`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Assembly2752.lean).

**Direct.** Suppose for every fixed message, on G, a signing
run with no output implies that the indexed loop gives up
on that hash. Then [`Signing.joint`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/SignRetryPrefix2752.lean)
with [`signing_avg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752GiveUpJointAvg.lean)
bounds the joint probability of G and no output by 2^−395.
The [two definitions of the joint program](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Uniform2752JointSeamAvg.lean)
agree. This argument takes the actual run implication as a
hypothesis and needs no intermediate `CandidateImage`.
Apply `FailureEvidence.direct`. The
[key allowance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/HonestPointwise.lean) is 2047/2^139.
With the smaller top bound the total is 725/2^142.
No separate cutoff cost is needed for failures already
covered by that implication.

**Split.** Otherwise use a common model count M as in §2
and the [cutoff](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/Alias29Cycles.lean)
C=3744996·101/4=94561149. Since z^C=2^404, the
[exponential bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/HonestSignCutoff.lean) gives

    Pr_{m,g}[M≥C] ≤ 2^16 / 2^404 = 2^−388.

This is an average over the message and the table for each
key. Equality at C belongs to the expensive side. The
remaining event is G, no signing output and M<C. Every
cause of an early return without output must be counted,
including faults. If that event implies loop exhaustion
on G, its average mass is at most 2^−395. To see this,
lift the count and run to the union of their domain and the
loop domain by restriction. On this space bound the event
pointwise by G and loop exhaustion, then integrate the extra
coordinates out of the larger event. The latter uses only
the key test and the seeded loop. Its bound is the
[weighted replay](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/RetryPrefixEvent2752.lean) of
[the retry recurrence](Uniform2754WorkerThreeRetry.md#2-exhaustion-with-a-prefix-weight).
The cutoff itself need not be known at the start of the loop.

More generally `FailureEvidence.split` permits early mass
2^−389 and requires eK≤28/2^133 and coverage of the joint
footprints by the common table. This leaves 63·2^−395 for
additional early causes if exhaustion uses 2^−395.
[`AverageSign.sum_tail`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/SignAverageMoment.lean)
multiplies the sum of the two per-message averages by 2^256.
No independence between different messages is used.

| Case | Key | Early or direct | Cutoff | Total | Left of 16,384 |
|---|---:|---:|---:|---:|---:|
| Direct | 717 | 8 | 0 | 725 | 15,659 |
| Split, early at 2^−395 | 717 | 8 | 1,024 | 1,749 | 14,635 |
| Split, early at 2^−389 | 717 | 512 | 1,024 | 2,253 | 14,131 |

All columns are in units of 2^−142, after summing over
messages. The denominator comes from
[`FAILURE`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/ShrincsGolf/Parameters.lean)=2^−128.
See [the top-search identities](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7dd212a8c8871b94eb3ac0ce36331a2b31b94150/src/HonestTopBudget.lean).

## 7. Check and scope

[RetrySetup](scripts/Uniform2754WorkerThreeRetrySetup.py)
checks the two setup exponents, the rounding reserve for all
26 possible lengths, (3) and the three width allowances,
and all three failure totals. It uses the rate bracket and
digest calculations in [RetryNumbers](scripts/Uniform2754WorkerThreeRetryNumbers.py).
From this directory run

```sh
python3 -IB scripts/Uniform2754WorkerThreeRetrySetup.py
```

The computations verify the accounting. The machine comparison
must still supply the top-tree and keygen facts, the visit
address and distribution rules, the cost and path comparisons
on both branches and the appropriate missing-output cover.
