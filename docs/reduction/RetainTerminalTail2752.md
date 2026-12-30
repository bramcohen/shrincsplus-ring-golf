# Evaluating the constant part of the last ledger at 2752

## Approach and estimate

In a Walk terminal panel of count k, the same quote is read at many
last-rank indices j. For j ≥ 6 the ledger is supported at length zero
in the flag variable. After restoring the scale of the Walk line,
the charge is independent of j and of the recent count. At load 28
this reduces up to 29 distinct rank indices to at most seven.
It applies to the already rounded rank prices. The outer ceiling
must still be taken separately for every tariff. At load eight a
profile of the partitioned replay counted 442243 calls to dot_product,
including short lines. The time saving at larger loads is uncertain.

## Proof

Write k for the count in the front window, s for the live count
charged to the last book and p for the remaining active count. Then
a ≤ k−s is the overlap used in the line. The source of a quote has
0 ≤ s ≤ k, p ≤ q−k−D and j ≤ s+p. Thus N=q−j−D−a ≥ 0.
The early count in the recurrence is max(0,recent−j−a) and does not
exceed N since recent+D ≤ q.

For j ≥ 6 the ledger at zero remaining steps is DEN times the indicator
of y=0. Induction on N gives DEN times 2048^N times that same indicator,
since the shifted argument y+1 is positive. The external line scale
is 2048^(3q+j), so the scaled factor equals DEN times 2048^(4q−D−a)
for every such j. This uses no rounding. Sum the already rounded
prices at j ≥ 6 separately per mask, then use only the entries with
y=0 in the quote, weighting each by the falling factorial of k−s
of length a. The remaining multiplier D! is common. The result is
identical to the sum of all original terms with j ≥ 6. All terms
j < 6 remain unchanged. This equality is checked on the integer
numerators before applying the outer ceiling.

For j < 6, one can also read each quote grouped by a. Within such
a group the falling factorial, the number of remaining steps and
the early count are constant, so the falling factorial may be
applied after the sum over y. The ledger recurrence is still used
at every y. The formulas have only nonnegative terms.

## Factored form for Lean

Inside Products.rear, use N=on−j where on=s+p. As before the
scaled factor for j ≥ 6, j ≤ on is 2048^on times the zero-step
ledger at x. The price sum therefore splits after
m=min(6,on+1). Keep the first m summands. If x>0, skip the other
summands entirely. At x=0 add the product of the constant factor
and the sum of prices at m through on. This replaces up to 23
triangles per rear coefficient with a single price sum at x=0.
It leaves at most six triangles and skips all high prices for x>0.

Prove this directly from the list recurrence. A sampled impulse
at position i+1 is zero for every natural i. Thus zipping a sample
of length L+1 with its tail gives the length L sample multiplied
by 2048, by induction on L. Repeating N times scales the impulse
by 2048^N. Split the natural sum by induction on the length of the
suffix and pull out the common factor. These inductions require no
evaluation of the price table and no numeric decision on a load.

## Checks and use

The five load-six panels matched separately. At load ten all three
full integer numerators matched the earlier panel calculation. The
load-ten run took 86.27 seconds with 370,540,544 bytes peak resident
memory. The partitioned reference took 84.04 seconds on a different
run. No speed improvement at load ten is established. Use the
partitioned script with the combined tail for larger-load checks.

Lean's shortRear_eq proves the column equality for every price array
and ledger. To use it in the factored tariff substitute shortRear in
each reverse correlation. Equality of the columns gives equality after
both binomial transforms. The outer ceiling and the fallback cases
are identical. This last substitution uses function congruence only.

## Reuse across s

For fixed k, D, recent count, mask, limit, rank index j below six
and front parameters, write W(a) for the dot product of the quote
at fresh count a with the ledger recurrence. Its length q−j−D−a
and early count max(0,recent−j−a) do not involve s. The requested
line before the common power is the sum of W(a) times falling(k−s,a)
over a ≤ k−s. Therefore cache the prefix of W already read for
any s with the same parameters. When a longer prefix is requested
extend it only through k−s. This last condition avoids evaluating
a ledger at a negative length. The limit remains in the cache key
because the isolated rear masks use it. A single W(a) can then
serve up to k−a+1 live counts. Evicting a prefix only causes its
recomputation.

With the shared overlap sums and the new prefix cache, the complete
load-ten numerators still matched at all three widths. The run took
59.87 seconds with 347,652,096 bytes maximum resident memory,
compared with 69.77 seconds and 362,332,160 bytes before adding the
prefix cache.
