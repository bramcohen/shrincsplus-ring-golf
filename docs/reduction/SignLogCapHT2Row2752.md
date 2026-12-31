# Composing the HT2 row at 2,752

## Approach

Keep the scan state, history and selected place as witnesses at
the next row. Let the prefix produce a launch request and require the
search proof for that request. From the launch use the HT2
continuation, allowing the failed cut as an alternative.

## Estimate

The prefix receives 3,075,642 ordinary cycles and no hashes.
From launch, 715,253,559 ordinary cycles and 2,100,738 blocks
suffice, for totals of 718,329,201 and 2,100,738.

## Proof

Carry the selected place and previous scan
invariant. Bind the fixed segment for the prefix. At its endpoint
apply the launch theorem. On success retain the old witnesses,
decoded state and HT1 request. On failure retain the cut. This
step does not require deterministic execution of a successful
prefix because a closed segment already meets the bound.

## Counted launches

The last conjunct of LaunchHT2 gives allCounts at the actual
launch. The search supplier takes that table proof and returns
a CountedRun. The success branch retains the tables at the next
request, and the failure branch restores them in the scan.
