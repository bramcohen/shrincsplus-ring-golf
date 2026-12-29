# Capped first pass on the refreshed answer table

## Approach

Keep the entire offer list produced on the nondraw part of the table.
The earlier priced input retains just the original prefix. This suffices
for HT1 and HT2. The owner and HT0 may continue to a larger limit.
The carry, ordered indices, length and exceptional events must be fixed
before looking at the draw table.

## Estimate

| Stage | Original | Capped |
|---|---:|---:|
| Owner | 722181 | 1150000 |
| HT0 | 898520 | 1100000 |
| HT1 | 1090041 | 1090041 |
| HT2 | 1328199 | 1328199 |

On a good original prefix with no bucket overflow the actual order has
at least the original length. Outside the additional shortage event it
has the capped length. The conditional probability bounds used here are
the three separate event bounds in CapRowBounds2752. They are hypotheses
on each fixed outside assignment. No independence of these events is
required.

## Proof

Use the order's own length as the domain of the embedding. Distinct
indices give injectivity. Rewrite the packet reads under installation
with Header.answer. The refusal identity translates list exhaustion
at budget 14 into exhaustion along that embedding. Apply the unit-policy
constructor. Unchanged stages can use the original priced input by
taking overflow and additional shortage to be empty.

For an unreached stage use the inclusion of the first capped indices
in the entire draw table. The failed event is empty by replay, so no
claim about execution of that artificial list is needed. In the reached
case replay transports the actual failure to the local experiment with
the same reference hash. The law is conditional on a supplied simulation
and the three exceptional event estimates.

## Lean

SignLogCapPriced2752 supplies the variable-length conversion. The check
script enumerates a reduced draw experiment and reconciles all four
lengths with the installed caps.
