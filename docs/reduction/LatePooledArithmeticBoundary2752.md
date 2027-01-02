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
