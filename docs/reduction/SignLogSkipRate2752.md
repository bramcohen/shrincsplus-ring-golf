# Physical skip rate on a refreshed tape

## Approach

Use the four-stage failure log to filter a digest pick and compare
the resulting skip event to the physical selector's skip kind.

## Estimate

At most 25 failed visits precede an active attempt. The existing
last-coordinate exclusion bound therefore gives skip probability at
most 1 − 1/120000.

## Proof

A missing pick or an excluded pick has skip kind. The physical skip
estimate subtracts the unfiltered pick probability and adds at most
the history length times the maximum mass of a last coordinate. This
is one minus the digest floor. On the product frame the skip indicator
depends only on the digest, so averaging the table coordinate leaves
this bound unchanged.
