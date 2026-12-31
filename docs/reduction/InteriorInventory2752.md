# Interior classification and payment inventory

| ID | Stage | Owner | Evidence | μG | Layout B | Seconds |
|---|---|---|---|---:|---:|---:|
| W17.II | 2 | astra-w17 | Selected partition replay and premise audit below | 0 | 0 | 0 |

The row records an audit only. No replacement or timing credit is claimed.

## Classification

From cee444f0a run `python3 -I -B docs/reduction/scripts/InteriorInventory2752.py`
at the repository root with this script added. The plan and band definitions
are identical at 5efba78c4. Read the six menus and the 75 digit pairs from
Lean. For every admissible date and branch, use the selected base-six
digit, filter the caps strictly below q, then include q. Compute the largest
strictly smaller endpoint with default zero. For every positive count
through q, exactly one interval contains it, open at the left and closed at
the right. This passes 61,200 tests. The 9,704 cases give 631 nonempty
groups of 1 through 52 cases. The sorted group and case records, with
fields k q endpoint predecessor branch date, space separated and LF terminated,
have SHA-256
`0e34b271aedb9c433223d03c9e8af01b8bdca899eda0efd37da45491120bae7e`.

## What the Lean interfaces establish

At 5efba78c4 the actual ticket source is `fromTickets k q lo hi (menuAt q rate)`.
`menuExact` supplies success, legality and clipping equality for an interior
event. In `unroundedPair`, `Source.covers` and `toPaths.dom` give the lower
bound for the selected schedule. The same paths give nonnegativity.
A grouped version needs the fiber sums of that schedule at the endpoints
above. Choosing a rate separately for each case would change the source.

At 7e95e7bd6 `advSix_eq` holds for every row and both vectors, without
an ordering premise. The existing `advance` still maps `advRow`.
At fb054d7bd `joint_of_pools` takes nonnegative schedules, coverage,
true group payment, pair caps and a total. Its payment premise uses unit
scale. In contrast `SourceCheck.bound` uses `handoff = 257/256` times
the case price and already rounds the prefix. Even at price 1 the amount
257/256 fits that bound and exceeds 1. This refutes dropping the factor
by implication alone. It gives no counterexample to either Lean theorem.

The reported strict replay at b9d8b741d sums to 2,220,522,489 ticks.
Scaling this sum by 257/256 and taking a single ceiling gives 2,229,196,405,
below 2,235,481,520. This arithmetic does not establish the payment
premise. A proof still needs the true contributions before prefix
rounding and an explicit accounting for the handoff. The choice of
interface is open.
