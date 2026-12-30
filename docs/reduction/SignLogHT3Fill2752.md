# Charging each insertion at its current index

## Approach

Keep the number of occupied slots when pricing the twin scan.
Use the sum over the remaining half-open interval for each frame.

## Estimate

For insertion n the request uses 14 steps, reply parsing and
storage 29, and the twin scan at most 7n + 8 by TopTwins.Layout.run.
This gives 7n + 51 steps. A first-pass reserve of 7n + 435 thus
suffices. The 17 ordinary cycles per hash block remain in the
separate block allowance.

## Proof

Split the interval at its first index. A successful insertion
moves the lower endpoint by exactly one. An exhausted row has no
insertion cost. For the smaller frame, bound the sum by the former
uniform charge times the number of free slots. The reply proof
uses HT3PendingLoop2752 up to its final numerical relaxation.

Twice the total of 7n + 51 on the first c indices is c(7c + 95).
Prove this by adding the last term at each successor. Each
suffix is a subset of this interval. At c = 7,183 this gives
180,925,404 steps per large frame.
