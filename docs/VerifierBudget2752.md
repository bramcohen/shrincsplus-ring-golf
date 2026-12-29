# Verifier limits from four draw-to-tree intervals

[LayerBudget.limits](../src/VerifierBudget2752.lean) reduces the
verification compression and cycle limits for the loaded 2,752-byte
image to `Remaining`. The fixed HASH is arbitrary and stays the same
throughout the execution.

[remaining_proved](../src/VerifierLayerRun.lean) establishes this
premise for all four layers, from PC 8188 through PC 11008. Each layer
covers rejected draws, failed checks and fuel cutoffs. Only states
that continue need to establish the tree entry.

[limits_proved](../src/VerifierLimits2752.lean) therefore applies
unconditionally. [images2752_verify_run](../src/VerifierReferenceExit.lean)
specializes the numerical bounds below to the three submitted images.
The [reference computation](VerifierReference2752.md) also establishes
which inputs succeed, and that every success uses exactly 2,257 blocks.

## Boundaries

[The loaded prefix](VerifierLoadedPath2752.md) handles both early
HALTs and reaches the first draw on a successful parse.
[Before and After](../src/VerifierBudgetFrames.lean) carry the
decoded records, supplied key, tables, image data and digest metadata.
`Before` includes the ordered pair and path cursor from the preceding
climb. `After` includes the tree entry with the correct short flag and
saved cursor.

`lower` applies [the tree and path proofs](VerifierPathBudget2752.md)
at HT0, HT1 and HT2 and transfers the saved information to the next
draw. At HT3, `last` supplies field 139 from the unpacked records,
the token from the digest metadata and the original key. It executes
the terminal segment, including the top edge and comparison.

## Charges

[LayerBudget.blocks and ordinary](../src/VerifierLayerBudget.lean)
allocate one block to the draw, the decoded sum to the chains and
one or two blocks to the leaf. The tree costs are separate. For
profile bits `a = k % 2` and `b = k / 2`, the loaded prefix takes
`549 + a + b` blocks.

| Layer | Draw through leaf blocks | Draw through leaf ordinary allowance | Tree and exit blocks |
| --- | ---: | ---: | ---: |
| HT0 | 437 | 23,568 | 8 |
| HT1 | 399 | 21,775 | 9 − a |
| HT2 | 437 | 23,520 | 8 |
| HT3 | 399 | 21,823 | 11 − b |

The ordinary allowance takes the rank bound less the 130 cycles of
the draw compression, 181 cycles for the checks, four setup cycles,
51 per plain digit and 55 per absorbing digit. It reserves 98 or 111
cycles for the initial pair writer and first limit increment, 32 and
17 for the later writers and two further increments. The leaf has
128 ordinary cycles available. The per-call allowance is 23 ordinary
cycles. `split` permits the plain prefix to spend 21 per call and
passes the remaining digit sum to the absorbing chains.

| Profile | Blocks through PC 8188 | Remaining blocks | Total ordinary allowance |
| --- | ---: | ---: | ---: |
| 0 | 549 | 1,708 | 208,613 |
| 1 | 550 | 1,707 | 208,616 |
| 2 | 550 | 1,707 | 208,616 |
| 3 | 551 | 1,706 | 208,619 |

The profile stays fixed across both columns. Combining their separate
maxima would overcount by two. The common upper bound is 2,257 blocks
and 208,619 ordinary cycles. With 130 cycles per block this gives
502,029 cycles, below the contest allowance of 550,400.
