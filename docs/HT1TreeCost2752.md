# HT1 positions and lazy call limits

[TreeCost2752.lean](../src/TreeCost2752.lean) evaluates the alternating
scan on the [candidate shapes](../src/Uniform2752Trees.lean). Four
right turns from the root of HT1 reach the unique short subtree at
depth 4. Its sibling is ordinary. Their parent is the last of the eight
modulus-256 joins at depth 3.

## Which demands reach the short branch?

The root is at depth 0. Positions below are zero-based and read from
left to right. `HT1.mixed` and `HT1.positions` check equality of the
entire subtrees at each position. The depth-6 modulus and widths alone
would not distinguish its ordinary and short children.

| Depth | Short positions | Ordinary positions | Demand per position | Short call limit | Ordinary call limit |
|---|---|---|---|---|---|
| 4 | 15 | 0–14 | 0–627 | 2,136 | 3,464 |
| 5 | 30–31 | 0–29 | 0–344 | 724 | 1,388 |
| 6 | 60–63 | 0–59 | 0–140 | 222 | 554 |
| 7 | 120–127 | 0–119 | 0–81 | 30 | 196 |

Each limit includes the entire subtree at one position. A sum across a
single depth counts each descendant once. Adding the rows together
would charge the same work repeatedly.

## How calls are counted

A tape supplies the two lists of the specified width at each join.
The labels can be arbitrarily dependent. [Pair.used](../src/Alias29PortPairStop.lean)
reads the left list first, alternates, and stops when the number of
matching pairs reaches the demand or the lists run out. After s reads
the two child demands are ⌈s/2⌉ and ⌊s/2⌋. The join pays s calls plus
the two requested child costs. A leaf costs zero.

At modulus one, all pairs match. At depth 7 the short child joins
two nine-entry lists. Demand 81 requires all 18 reads and both lists
take six reads each, giving exactly 30 calls. The ordinary child uses
modulus 16 over two 69-entry lists. Each 69-entry list takes 17 reads
from the two nines, plus six reads for each nine. Its full cost is
29. Including all 138 reads of the modulus-16 join gives the limit
138 + 2 × 29 = 196.

At depth 6 a short modulus-17 join therefore costs at most
162 + 2 × 30 = 222 calls. The two short modulus-32 joins one level
higher each cost at most 280 + 2 × 222 = 724. At depth 4 the short
modulus-131 join costs at most 688 + 2 × 724 = 2,136.

`HT1.demands` proves that every request respects the corresponding
width. A zero request keeps its position and costs zero. The theorem
`split` expresses the total as the reads strictly above a chosen depth
plus the costs of all requests at that depth. At depth 4 this gives
an upper bound of 47,184 + 15 × 3,464 + 2,136 = **101,280** calls.

## Exponential price of the short branch

[Uniform2752ShortBranch.lean](../src/Uniform2752ShortBranch.lean) proves
`HT1.short_subtree` for any fixed demand through 627. At the signing
rate z = 2^(16 / 3,744,996), the result is **E[z^calls] ≤ z^1598**.
An individual traversal can still use 2,136 calls.

The proof uses seven independent tapes of uniform draws in [0, N),
with N ≥ 2¹¹⁹. Each join takes its left list from the first half of
its tape and its right list from the second half. The scan then reads
the two lists alternately. The eight children at depth 7 have only
modulus-one labels, so their costs are deterministic for each demand.

| Depth | Tapes | Draws per tape | Modulus | Demand and upper price |
|---|---:|---:|---:|---|
| 6 | 4 | 162 | 17 | 147 through 112 outputs, 159 through 140 |
| 5 | 2 | 280 | 32 | 501 through 302 outputs, 516 through 344 |
| 4 | 1 | 688 | 131 | 1,598 through 627 outputs |

Each price includes both child prefixes. For example, at depth 4,
after s reads the bill is s plus 501 for each child and another 15
for each child that supplied more than 302 entries. This gives a base
of 1,002 and an increase of at most 718. The [depth-5 calculation](HT1JoinPrice2752.md)
uses the [depth-6 price table](HT1ShortCost2752.md) in the same way.
The tiers give upper bounds even at zero demand, where actual calls
are zero.

Reducing a uniform draw modulo d can give some labels more weight.
[Uniform2752RawPrice.lean](../src/Uniform2752RawPrice.lean) couples the
whole tape to independent uniform labels using the [complete blocks
of size d](JoinTails2752.md). For at most 2¹⁵ draws and d ≤ 2⁹, the
probability that any draw falls in the last incomplete block is at
most 2¹⁵ × 2⁹ / N. Even charging an increase of 300,000 on that event
adds at most 2⁻²⁴ to the mean. For positive demand, `Raw.price` adds
one unit at that scale before rounding. The kernel checks the resulting
endpoints at 302, 344 and 627 outputs.

## Scope

Both estimates assume the child lists are available and include the
case where the scan exhausts them with too few matches. The deterministic
limits allow dependent labels. To apply the exponential price to the
signer, the demand must be fixed before the fresh tapes are sampled,
and the signer must supply the stated distribution and independence.
The surrounding work and the conversion to compression blocks remain
open.

Run `lake build +Uniform2752ShortBranch` to check the placement, limits,
reduction and subtree price.
