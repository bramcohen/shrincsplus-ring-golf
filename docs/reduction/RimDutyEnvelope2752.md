# A checked duty deck and a signed-safe rim accounting envelope

The terminal-radius route has two separate obligations. A deck
must pay the first-loss bound on every well history. Then its
weighted duty price must fit the retained budget. The existing
generic theorems allow changing the deck while keeping all
public outputs and numerical limits.

## Where the independent provider connects

Let Y be the existing shared joint table and E any `LossDeck`.
From `fourCheck_joint` and the existing `sharedReady`, obtain
`FourDirect guide (fun _ => Y)` exactly as in
`LocalFourNatural.four_at_natural_four`. For
`due : Due guide E`, use the following already available
chain at unit `2^500`:

```text
sum retainedAt
  <= retainedPrice (fun _ => Y) E             [retainedFour plain due]
  <= directPrice (2^500) Y + dutyPrice E + 123/1000
                                               [combinedPrice]
  <= 1136 + 123/1000.
```

The last line uses the existing common-pair direct bound
`1016573717 / 10^6` and the original terminal allowance
`117578906 / 10^6`. Their sum is 1134.152623. This leaves
1.847377 within the 1136 bound. Keep the 123/1000 supplement
outside that comparison. This route does not need
`LocalFourNatural.four_at_natural_four` or
`RetainAssembly.retainOfCommon`, which specialize to the
old natural deck. Expose the generic adapter through an
import graph containing the direct provider but no old
natural-deck specialization. Any other consumer that still
needs the old natural deck remains part of the footprint.

The new evidence is genuinely pointwise at the physical
boundary. For each width, load 3 through 28, label d, date
b≤7 and well history g, supply the `Due` comparison of its
actual firstLoss to E at `detail b.val g`. Two histories
sharing the same detail must both be paid by its value.
The finite `lossRoll` evaluation alone cannot supply this
proof. Keep `dueAt` unchanged so date seven pays band three
and the other dates pay band four.

## A one-sided arithmetic check for the signed continuation

The duty price calls `lossRoll` on each pointwise restricted
deck. Its `taggedEstimate` applies positive `dualScan` and
`scan` weights to `mixedPrice`. Inside a fixed scan term,
`pairedMixed` combines line coefficients with the signed
orientation average and the difference of the n=2 and n=0
lines for the sent branch. A componentwise upper substitution
at that difference is valid only after establishing the
resulting coefficients' signs.

For each fixed scan term, expand the finite powers evaluation
and collect coefficients over the actual successor Marked
state. Let c_s be the resulting rational coefficient for
successor s. Keep the existing branch cut `n < k`.
When that branch is live, its continuation bill is
`max(0, sum_s c_s * V_s)`, where the true continuation is
nonnegative by `lossNN`.

Given nonnegative upper continuation values X_s with
V_s≤X_s, let c_s^+ = max(0,c_s). Then

```text
max(0, sum_s c_s * V_s) <= sum_s c_s^+ * X_s.
```

For a nonnegative coefficient this follows from V_s≤X_s.
For a negative coefficient the original term is nonpositive.
Sum the comparisons, and use that the right-hand side is
nonnegative. Among nonnegative linear upper coefficients
valid for all nonnegative continuation values, c^+ is
componentwise minimal. Test completeness of a candidate
coefficient at each successor by setting its continuation
to one and the others to zero. Collect duplicate successors
before this construction, since cancelling signed coefficients
can reduce the resulting upper price.

If a proved lower continuation vector L is available, a
tighter check is

```text
max(0, sum_s c_s * V_s)
  <= max(0, sum_(c_s >= 0) c_s * X_s + sum_(c_s < 0) c_s * L_s).
```

The same proof uses L_s≤V_s for the negative terms.
The positive-part version with L=0 needs only a nonnegative
upper checker. Neither comparison moves a maximum through
the outer scan sums or across the two duty bands.

Multiplying the row comparisons by the nonnegative scan
weights and adding them gives the `taggedEstimate` comparison.
A backward induction through the outer addition of the
restricted E and the final max proves the row caps on
`lossRoll`. The starting `rootMix` and the table weights
are nonnegative, so their weighted sum provides
`dutyPrice E ≤ 117578906 / 10^6` once the exact arithmetic
check passes. Clear denominators after collecting each signed
row, with explicit positive scales. When all collected
coefficients are nonnegative and E is nonnegative, the
inner maxima are redundant. The pilot can test this property
before deciding whether to pay any positive-part excess.

## Pilot and price boundary

One low-load and one high-load probe should record how many
physical detail states the Due interface needs, how many
distinct signed rows remain after aggregation, and the
extra weighted charge from deleting their negative parts.
Check the same retained theorem and the actual terminal
allowance on both. The older Warm-to-Radius cut collapses
from 734,696 S2 member bytes to 86,280 bytes when the old
Radius supplier is reimported. A matched pack needs the
new provider to retire that dependency. This route is
within RP-1 and has no separate low/late numerical margin
or size credit until verified.
[Generic duty boundary](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296313991) · [Warm dependency cut](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296293671)

## The signed local coefficients are nonnegative on the needed domain

The signed expansion above can be checked symbolically without
charging positive-part excess. Fix width u, date b, mask m,
and a local count triple (k,total,t), with t≤total and t=0
when b<2. Realize the counts on the index type

```text
Fin k ⊕ Fin t ⊕ Fin (total-t).
```

Assign centered status to the first block, released at date
b−2 with fixed other fields to the second block, and pending
status to the third. Let S consist of the last two blocks.
Then `(live g).card = k` and S has size total. If b≥2 the
second block is exactly its intersection with `layer b 2 g`.
If b<2 the second block is empty and that layer is empty.
The last block belongs to `old g b` because pending is
neither centered nor released. Thus S is a subset of the
eligible set, and the layer-two intersection has size t.

Invoke `markSliceEq` on this artificial realization.
Its hypotheses require only the eligible subset, so the
proof does not assume a physical `Well` trace for those
chosen statuses. The exact result is the sum of `whenPaid`
times F at outgoing (j,z) pairs. Every `whenPaid` is
nonnegative: it is zero on the disallowed branch and
`unitNonneg` gives nonnegativity otherwise. This gives an
exact nonnegative linear functional in F. Equivalently, each
collected coefficient is nonnegative by applying the equality
to the indicator of its outgoing pair. The construction is a
proof witness and does not need to be enumerated by the
numeric evaluator.

In `planned`, total is the sum of the layer-two, layer-three
and old scan counts, and its parameter t in `pairedMixed`
is the layer-two count. Thus t≤total. At dates 0 and 1,
require the layer-two count and its marked count to be zero.
This holds at date 0 on every `lossInitial` origin, which
also has zero layer-one count and mark count. The advance
to date 1 takes the old layer-one count and mark count into
the two layer-two fields, by `Counts.advance` and
`Marked.step`. The dual scan at either early date therefore
has only t=0. At later dates the first count condition alone
suffices. This invariant covers the actual root evaluations,
including all abstract successors addressed by the scans.

Consequently, for a nonnegative deck the inner clamps and the
outer `max 0` in `lossRoll` agree with their arguments on
this domain. The inner signed sum is now known to be
nonnegative when the continuations are nonnegative. To
prove additivity on two nonnegative decks, induct backward
from the terminal value. Use linearity of the collected
pair coefficients, then the nonnegative scans above them,
and finally addition of the two local charges. The same
early-age conditions hold for each successor where needed.
At the root `lossInitial` satisfies these conditions for
every origin in `rootMix`.

In particular, let E3 and E4 be the original pointwise
restricted forms of one nonnegative deck E. Their sum
agrees with E at every date because `dueAt` chooses exactly
one of three or four. Apply root additivity and then
linearity of the outer weighted root sums. The sum of the
two band contributions to `dutyPrice E` is exactly the
single unrestricted evaluation of the deck, with the same
positive weights and scale. Keep the two bands in the
physical `Due` proof. The single-pass equality is for
the numerical price, so it does not combine or weaken the
two physical first-loss comparisons. This may save
duplicated recurrence work. It adds no byte credit until
the measured producer is selected.
