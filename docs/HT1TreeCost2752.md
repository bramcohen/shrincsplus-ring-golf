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

## Scope

These are deterministic limits for the lazy traversal with the input
lists available. Exhaustion bounds the number of reads even when the
scan returns too few matches. The traversal does not prove availability
or the chance of a shortage. Applying a local moment table additionally
requires proving the label distribution and any independence it assumes.
The complete service still needs the surrounding work and the conversion
from calls to compression blocks.

Run `lake build +TreeCost2752` to check the placement, decomposition and
limits. All numbers come from the public shapes and the stopping rule.
