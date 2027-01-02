# Terminal Late.direct computation using pooled controls

This is an alternative at the physical `satCompute` boundary.
Keep the existing deck agreement, census interpretation and
kernel recurrence. Replace the detailed terminal provider
using the same proved pool-control inequality. The source
question is whether the old selected detailed bills can
leave the closure. The numerical question is whether the
coarser invoice stays affordable.

## A terminal provider from the pooled field

Fix valid date, width, load `n`, and positive scale `s` as in
`Uniform2754ChainLateProofSatBill.satCompute`. Let
`O(i,k,r)` be the natural-valued existing pooled invoice.
Define a synthetic Sheet by

```
S.other i k r = O(i,k,r)
S.kept i w    = O(i,w.k,n-w.k).
```

Assume the existing `Controls` comparison on the pooled
field. For any tracked `w`, `Badges.raised` gives a tracked
`Badges.boost w` and its size proves that `r=n-w.k` is
admissible. The `lastMono` use in the existing `satCompute`
proof gives `lowerLast ≤ coarseLast`. Apply the control at
that admissible `r` to obtain

```
lowerLast k p b c a e g ≤ (O(a,w.k,n-w.k) : ℚ) / s.
```

The right side is the decoded detailed value of
`Kernel.lift S` at the boosted window. The definitions of
`detailTable`, `decode`, and `Kernel.lift` give this
identification at the existing scale. This supplies the
`last` premise of `satCompute` using the same pooled
control. The theorem `upperPool` is independent of the
detailed table argument `J` and permits a suitable dummy
`J` in its page expression before comparing the pooled
projections.

For each valid window let `a=w.x+w.y+w.z`. Since the
interval `[a,n-w.k]` contains its largest element, the
infimum of `O` over this interval is already at most
`S.kept i w`. Thus the `Sat.menu` minimum is
the interval infimum on this Sheet. The existing
`Sat.Invoices` interface permits any common coarse witness
`r∈[a,n-w.k]` across the four dates in the block. Its
smallest admissible fine invoice for this branch is

```
min over r∈[a,n-w.k] of (sum over c : Fin 4 of (S b c).other i w.k r).
```

Finiteness and nonemptiness give a witness at the minimum.
The pool invoice remains the checked sum at `n-w.k`. An
even tighter variant would permit one witness per date.
The existing `menuOther` pointwise bound allows this by
summing the four per-date inequalities. The current
`Invoices` statement requires a common witness and would
need a new constructor or an adapter for the latter variant.

This source split must keep the original `sourceDeck`,
`Controls`, scaling and the `Ending.library` data actually
used by `upperPool`. It can discharge only the migrated
detailed support using pooled controls. The 334,482 R4 bytes
that Cedar exposed at the SatBill edge are an optimistic
ceiling for all replacements there, before recovery of
the unchanged consumers. This route gives no independent
credit to the larger 2,421,751-byte SatDirect restoration.

## Exact model stress test

Use the unrounded-intermediate Python recurrence of
`3c6b03246fcb4370ace06f8b7f796e4f4f17affb` on the same
rate and level banks at `2a3215ed5d`. Keep the exact model
for all nonterminal steps. For each terminal fine state,
replace the selected detailed minimum by the pooled invoice
at the witness `r=x+y+z`. Keep the existing terminal pool
and convert the three opening numerators to ticks using the
same exact fee multipliers.

| Load | Existing model ticks at widths 16, 32, 64 | Coarse-only model ticks at widths 16, 32, 64 |
| ---: | :--- | :--- |
| 7 | 38,763 / 2,545 / 21 | 1,180,408 / 77,453 / 611 |
| 17 | 52,936,373 / 8,511,534 / 70,645 | 647,712,753 / 104,133,811 / 864,266 |
| 28 | 5,296,470 / 2,559,655 / 24,225 | 23,813,481 / 11,134,684 / 103,259 |

For load 17 I also minimized over the full admissible range of
the common `r` and then over four independent witnesses.
Both screens reproduced the coarse-only charges in the table
at every width. This checks the wider coarse choice against
the same bank. It does not rule out stronger pooled controls
from a different bank.

The existing exact direct model totals 670,307,686 ticks.
Replacing load 17 alone in that model increases it by
691,192,278 ticks to 1,361,499,964. This is over both
the direct cap 916,012,808 at late allowance 1326 and the
direct cap 1,035,550,472 at late allowance 1440. Even the
width-16 change at load 17 alone uses more than the larger
allocation's entire available gap. This rules out wholesale
replacement with the current pooled bank in those plans.
Selected terminal compression at lower-cost loads would
still require a paired reachability cut before size credit.
Correspondence of the Python recurrence to the Lean one and
the size and kernel changes remain open. No Lean was run.
