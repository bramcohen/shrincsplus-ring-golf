# Shared HT3 price for the capped signer

## Approach

Use the unrounded scan price and Rows.exact_cost in the two
ledgers of [termination](SignLogCapTermination2752.md). This
changes the entry allowance in the implication to termination.
The active region, predicates, decoded visit and cap edges stay
the same. The earlier Local certificate remains available for
a smaller top bound.

## Estimate

The top call can spend 609051 blocks and 7299987591 ordinary
cycles. Add 4 entry instructions and at most one block and
55530 ordinary cycles at exit. Scan costs one block and 425.
Charge all four paid rows together at 8924590 and 2773897842.
Keep one million ordinary cycles for the final rejection.

## Arithmetic and proof

Use budget p i j as defined for the capped loop. For either
price, attempt is at least 2^21 times scan. On a live scan
the first summand contains one unit of scan. A skip consumes
that unit. A paid transition also reduces the remaining count
by one and the remaining rectangle width by an additional
2^21, so it consumes one attempt as well. An inactive successor
needs only finish. Induct on 2^25 − i and use FixedSegment.bind
at the scan and paid cut points.

The initial rectangle gives 2^22 scans and 15 attempts in
the combined bound. The two totals including entry are

    609052 + 2^22 + 15·8924590 = 138672206
    7299987591 + 55534 + 425·2^22 + 15·2773897842 + 1000000
      = 50692089955

Adding 130 per block gives 68719476735. This leaves a strict
margin below 2^36.

## Lean cost

Separate the two constant rows in bounds, use linear arithmetic
and reduce only the closed totals in the kernel. The induction
uses symbolic indices throughout. No tree, image or row needs
to be expanded to compute the total.
