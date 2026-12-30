# Comparing stopped trees from caller reports

## Approach

Use one report at the return address and a physical prefix from the
start of the stopped run. The prefix can include the reveal and call
from a preceding tree. The next ready state records those steps for the
following run.

## Estimate

For a success, the return to reveal costs at most 684 times the selected
depth plus 682. A zero return adds four steps. Charge the reveal and call
to the next run, since they follow the current stop.

## Proof

Assume the representative success bit agrees with a caller status of one,
with zero on a representative miss. On success also require trace inclusion
and equality of the selected target to the one at the actual first
reveal. Only stopped execution endpoints are quantified.
Compose the physical prefix with the report path. The lower output and
the handoff carry the same target word, so the next request or owner
entry has the selected target. Compose the lower frames on either side
of the stop separately. On a miss use the zero dispatch theorem.
