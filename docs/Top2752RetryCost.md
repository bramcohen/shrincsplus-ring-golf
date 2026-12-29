# Keygen retry allowances

[Top2752RetryCost.lean](../src/Top2752RetryCost.lean) checks the
[retry arithmetic](reduction/KeygenFuel2752.md#retry) for the 2,752-byte
image. All definitions below are in `Alias29.U2752.Top.Mem.RetryCost`.
The results are conditional on the execution proofs meeting the local
allowances.

## Descending order

`steps n` and `blocks n` sum the allowances for frames `n + 1` down to
2, matching [`batchDown T n H`](../src/Top2752Recovery.lean). Both
are zero at n = 0. For n < 410 the induction can use

- `steps_join` to replace `steps (n + 1)` with `join (n + 2) + steps n`.
- `blocks_join` to replace `blocks (n + 1)` with
  `2 * capAt (n + 2) + blocks n`.

For n tips above the 410 joins, `steps_tips` and `blocks_tips` add
645n steps and 5n blocks to the join totals. The root search is
outside `batchDown` and adds no HASH blocks.

## Totals

| Charge | Range | Step allowance |
|---|---|---:|
| Tips | 412 to 823 | 265,740 |
| M, complete each old list | 2 to 411 | 3,921,475,498 |
| G, traverse each output grid | 2 to 411 | 65,375,802 |
| H, process hits | 2 to 411 | 2,513,537,298 |
| A, filter and advance | 2 to 411 | 464,180 |
| Root search | 1 | 412,807,016 |
| **Retry total** | | **6,913,925,534** |

`components` checks the four join sums by kernel reduction of a
natural-number recurrence proved equal to the finite sums. `blocks`
uses the same per-frame allowance and [`bnd_total`](../src/Top2752ScanBlocks.lean)
as the existing compression count. The 115,020 join blocks and 2,060
tip blocks give 117,080 blocks in total.

`charge` turns the step and block bounds and the cycle inequality of
`Fair` into `mR = 6,913,925,534`, `BR = 117,080` and
`XR = 27,655,702,136`. The [integer checker](reduction/scripts/KeygenFuel2752.py)
provides an independent calculation of the six step charges.
