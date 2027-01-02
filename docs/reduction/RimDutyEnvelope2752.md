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
