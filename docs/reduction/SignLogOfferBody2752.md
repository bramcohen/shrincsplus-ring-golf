# Screen and return inside the lower offer

## Approach

Run the digit counter one turn at a time. Isolate the variable-length
pair scan on a slice containing exactly its nine rows. Use fixed windows
from the resulting mask comparison or the earlier count rejection
through the appropriate two-instruction return.

## Estimate

The three screen budgets are 386, 353 and 452 cycles. Combining the draw
and split constant of 3146 with these budgets and twenty times the
respective row maxima gives 11452, 12179 and 11538. A draw miss already
returns within 73 cycles. No ordinary instruction issues a hash query.

## Proof

The left pointer advances eight bytes per turn while the remaining
digit count decreases. At the final check the accumulator equals the
number of adjusted digits below the layer threshold. Insufficient
counts go straight to refusal. Otherwise the reset sets the mask to zero.
The row scan loads nine digits, skipping the rest of a row as soon as
a threshold fails and recording each preceding visit. All its jumps
are internal until the scan finishes. Comparing with the full mask
therefore gives the existing screen predicate. Refusal increments
the stored counter once and chooses zero or four. Success returns one.
All returns preserve the digit memory, stack base and caller link.

Concatenate the draw, split and screen witnesses, keeping the original
status and refusal formulas. Since each instruction avoids the lower
stops, the resulting execution supplies both a prefix and its empty
query trace. Composing with entry and exit charges the single packet
query exactly when the call is made.
