# Keep the pooled Late arithmetic without importing its priced recurrence

The pooled Late accounting can remain available to replacement
Heavy, Late and low providers. Its current import of
`Uniform2754ChainPrefixProofFinalCost` brings in the old
ordered-price computations. The arithmetic itself needs only
the previously proved physical row split.

## Proof and import boundary

Move the three `PooledRows` declarations `charge`, `combined`
and `row` to a light module importing
`Uniform2754ChainLateProofSplit`. This already imports
`Uniform2754ChainLateProofCell`, which supplies `cell`, `small`
and the `Edge.late` definition through EdgePrice.
The Split module supplies `splitCell`.
Neither argument below needs a certified priced page, a
`Complete` deck or a `Census.priced` comparison.

- `charge` masks dates below 32 and uses the same physical
  `cell` above that cutoff. To prove `combined`, unfold
  `Edge.late`, distribute the positive constants 10^6 and 2^20
  through the finite sums, and exchange the width, load and
  date sums. At an active date the terms agree by the
  definitions of `smallBill`, `tableCost` and `cell`.
  At an inactive date they are zero.
- `row` uses `splitCell` at each admitted date and substitutes
  an upper bound for the direct component. Its other two
  addends and the date cutoff agree termwise.

The `Rows` pooled declarations in
`Uniform2754ChainLateProofDpPooledCore` can then import this
light module and `Uniform2754LateRowParts`. For `pooled_split`,
apply `combined`, eliminate q<3 using `small` on active
dates, and distribute the three sums using `splitCell` on
the remaining q≥3, j≥32 cells. The cap lemmas are finite
monotone summation with the same 1199570944 tick endpoint.
Their proof and statement need no replacement arithmetic.

To preserve existing clients that use the old broad imports,
leave the legacy modules reexporting their prior providers
and the new light arithmetic. Put the declarations in one
place with their original names. An alternate provider imports
the light module directly, while older consumers that still
need the ordered-price proofs can import the old umbrella.
A file already importing an old umbrella needs its own
migration before this split can give byte credit.

## Simulated import cut

On bundle `fd9c27ff721fab7e5b86e1c5c6ff03b93525a128`,
I used the repository header parser and Git blob lengths
from both the Reduced certificate and Images roots. The
three cuts remove the incoming HeavyInputs and LatePort
edges and all four SourceLow edges in CertificateLow.
I modelled the light arithmetic by substituting the Split
import for the FinalCost import in the pooled core.
The light module would add a small amount of source.
The following are raw reachable old bytes and exclude that
replacement cost.

| Three-provider overlay | Old modules exposed | Raw bytes exposed |
| --- | ---: | ---: |
| New providers consume no pooled core | 3,829 | 17,756,175 |
| New providers consume the existing pooled core | 3,148 | 15,129,694 |
| New providers consume only the light pooled core | 3,821 | 17,740,780 |

The light overlay exposes another 673 modules and 2,611,086 B
relative to retaining the old pooled core. Relative to the
cut that keeps no pooled core, it preserves only eight old
modules and 15,395 B. This recovers the majority of the shared
cut in the graph model. Changing the import on its own with
all other providers present makes zero old modules unreachable.
The effect belongs inside the Heavy/Late/low migration.
It carries no separate size or numerical credit until those
providers and the measured packed closure confirm it.
[Shared closure issue](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296458642)

## The SatDirect path is a separate restore

On the same three-provider cut with the light pooled arithmetic,
retaining `Uniform2754ChainLateProofSatDirect` still restores
787 modules / 2,964,073 raw B. Retaining only
`Uniform2754ChainLateProofSatRoots` restores 665 modules /
2,567,869 raw B. Most of the restore therefore survives
removing just the old terminal pricing wrapper.

There is a narrower import seam inside the generic root proof.
`SatRows` uses `runSheet` for the per-date book and
`Sat.roots` uses `entry` and `Packed.beginning`. These three
definitions require only the existing sheet step, the lift and
boost constructors, and the binomial root sum. The rest of
`PacketBack` proves conversion to `Badges.back` and to the
specialized ending library. The existing `beginningEq` is
also a conversion to a previously priced physical recurrence,
rather than part of the definition of the natural root sum.

Factor the three definitions through `PacketStep` and their
light structural imports. Keep the conversion lemmas with
legacy callers. In the matched source graph, modelling that
split by keeping only `PacketStep` below `PacketBack` reduces
the generic SatRoots restore to 367 modules / 1,198,280 raw B,
an improvement of 1,369,589 raw B. Keeping `SatBill` or
`SatDirect` still restores their complete prior footprint
through parallel imports. This narrower book split works in
the model only if the replacement keeps `Sat.roots` while
supplying the physical invoice comparison independently.

A precise sufficient physical interface uses the same
`Sat.Invoices n S I` and an agreement proof for the deck D
used by the per-date book. For each paid date p, prove

```text
Late.direct p k i <=
  Late.scale k i * (Load.unitCap k *
    (entry u n (block p) 0 D (cuts n) (menu n (S (block p).val (digit p)))
       / (u^n * satUnit n))).
```

Read the numerator and denominator in rationals. In this
statement u is the actual width and n is i.val+1. Sum the
date bounds and apply `Sat.roots` with the same S and D.
The positive original scale and unit cap transport the
integer opening bound. This reproduces the existing
`Census.satDirect` consumer. The numerical page checker
supplies only its opening bound. It cannot replace the
physical invoice comparison by rechecking the opening.

The current `satPrice` proves that missing comparison from
`pricedLower` using coarse terminal Controls and the fine
`lowerLast` bound. A new production proof needs equivalent
coarse and fine terminal guarantees on its own sheets, and
the same `satUnit`. Reusing `satPrice` through its full import
closure gives no book-split savings. These are conditional
raw-source numbers, with no new Lean checked and no packed
credit.
