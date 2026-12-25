# HT1 cost above two short children

[Uniform2752ShortCost.lean](../src/Uniform2752ShortCost.lean) prices the
lazy scan at one depth-6 HT1 join. It uses the candidate modulus 17, two
input lists of 81 and an output cap of 140. Both inputs here come from
[short children](../src/Uniform2752TopTree.lean). The ordinary depth-7
join in [pairHT1_7](../src/Uniform2752CapsHT1.lean) also targets 81, but
uses two lists of 69 with modulus 16 and needs a different cost table.

At the signing rate z = 2^(16 / 3,744,996), the checked inequality is
**E[z^calls] ≤ z^159** for every demand up to 140. This is an exponential
moment bound. An individual scan can cost 222 calls.

## What the scan charges

The two lists alternate, left first. After s reads there are
p = ⌈s/2⌉ ⌊s/2⌋ pairs. The scan stops when enough pairs match or both
lists are exhausted. At modulus one all pairs match, so the number of
reads depends only on the requested output count.

Each short child has two nine-entry lists. Each of those comes from a
3 × 3 join. On good child inputs, `child_calls` identifies the exact
[lazy call count](../src/Alias29PortAll.lean) for every demand. A full
child uses 18 + 6 + 6 = 30 calls. The parent pays one call per read
plus each child's cost for the number of outputs actually read. The
full charge is 162 + 30 + 30 = 222.

## Ordered child reads

[LazyPairScan.lean](../src/LazyPairScan.lean) gives a first-pass join that
can stop and resume. Each read pulls one child entry and compares it with
the opposite buffer in arrival order. If one read finds several matches,
the caller takes the requested prefix and the rest stay available.

For example, take left entries 2, 4, 3 and right entries 0, 6, matching
on parity. The fourth read brings in 6 and discovers (2, 6) then (4, 6).
A request for three pairs returns through (2, 6) and leaves (4, 6) in
the buffer. Raising the request to four needs no more reads. Asking for
five consumes the last left entry and still returns only four pairs.

[LazyPairCounts.lean](../src/LazyPairCounts.lean) proves that the length
of the discovery list after each half-step equals `Pair.cntP`, including
repeated labels. Consequently `reads_eq` gives exactly `Pair.used` reads.
The returned pairs are the first requested pairs of the full discovery
list, or all of it on shortage. `stable` allows either unread suffix to
change. `resume` gives the same final buffers as a direct request for
the larger total.

[LazyPairSites.lean](../src/LazyPairSites.lean) uses both buffer lengths in
`ht1_cost` under the same good-child and fresh-draw hypotheses as
`raw_full_bound`. For the [lower-tree shortage tests](JoinTails2752.md),
`Order.short_iff` identifies a short output with `Fixed.short`. Each child
must enumerate its fixed address set exactly once. Its order may depend on
the answers for this last result, since a shortage exhausts both lists.
The cost estimate uses the specified 81 + 81 order.

## Computing the bound

For t requested outputs and p pairs formed, the match count has mean
p/17 and variance 16p/17². The next read occurs if fewer than t pairs
match. When d = p − 17(t − 1) is positive, `tail_le` uses the one-sided
variance bound 16p / (16p + d²). Otherwise a bound of one suffices.
The zero-demand case has cost zero.

[Pair.ex_used_le](../src/Alias29PortPairStop.lean) sums these upper
bounds times the increase in work at each step. The integer calculation
rounds the bounds up on a 2²⁴ scale. At demand 140, `top_score` gives
an upper bound of 2,652,763,760 / 2²⁴ on the expected calls for independent
uniform residues.

For independent uniform raw draws in [0, N), N ≥ 2¹¹⁹, the proof uses
[the padding argument](JoinTails2752.md) on all 162 coordinates. If any
draw lies in the incomplete final group of 17, the bound charges the full
222 calls. The additional expectation is at most 222 × 162 × 17 / N.
One unit of the 2²⁴ scale pays this for every positive demand.

For w ≤ 222, z^w ≤ 1 + w × (1001/1000) × (z − 1). Applying this to the
mean bound and rounding up to whole calls yields `price`. Both
`moment` and `raw_moment` use this same monotone table.

| Requested outputs | 0 | 1 | 10 | 35 | 70 | 105 | 139 | 140 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Exponent in calls | 0 | 36 | 67 | 98 | 123 | 144 | 158 | 159 |

## Scope and reproduction

`raw_full_bound` takes two good short children and a fresh uniform
162-coordinate tape for the parent. It uses a single local shape and
does not assume a count of such positions. The service-cost proof must
identify these positions in the candidate tree, establish availability
and freshness, price other child combinations and higher joins, and
relate the charged calls to compression blocks. The cost of searching
the resulting offers is separate.

Run `lake build +LazyPairSites` to check the scan and both applications.
`Uniform2752ShortCost` computes the entries from the public parameters.
To inspect the whole table, import
`Uniform2752ShortCost` and run the following Lean command.

```lean
#eval IO.println (toString ((List.range 141).map Uniform2752.ShortCost.price))
```
