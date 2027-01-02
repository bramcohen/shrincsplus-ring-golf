# Retained front: the sieve certificate interface (2,752)

Interface note for the front bound of
[RetainedContact2752 §6](RetainedContact2752.md), eq (5). It fixes the
definition of `frontNumerator`, its relation to
`Uniform2752InteriorBandSieveUpperRef.upperRef`, and the statement of the
612-case theorem. Both sides (the consumer of the bound in §6 and the
certificate) use this convention. No proof is given here.

## Evidence for rows 3.2.3.1.1 and 3.2.3.1.2

Use branch `bramcohen/astra-w19-supplier` at
`33f612f59a15298ac52a686e2d142243cc6b174a`. The source is
[ReaderFrontCases2752.md](https://github.com/bramcohen/shrincsplus-ring-golf/blob/33f612f59a15298ac52a686e2d142243cc6b174a/docs/reduction/ReaderFrontCases2752.md)
with [its Python check](https://github.com/bramcohen/shrincsplus-ring-golf/blob/33f612f59a15298ac52a686e2d142243cc6b174a/docs/reduction/scripts/ReaderFrontCases2752.py).
The check reads the tariff and dated words at ab44c1498 from
`bramcohen/opus-e1-transport` and the rowL entries at 3ebc95883
from `bramcohen/opus-d1-front-sieve`. At each of nine endpoints there
are 36 false cases and 32 true cases, for 324 + 288 = 612.
Each comparison uses seven digits less than 2^225. Equality
of the packed naturals implies equality of all seven entries
by successive remainders and quotients by 2^225. Rerunning
the script reproduced all 4284 fields. The packing width
does not change the 2^224 price scale. These finite checks
do not discharge rowB_eq or the Lean upperRef comparison.

## Convention

All values are integer numerators on the `2^-224` grid
(`Uniform2752InteriorBandSieveUpperRef.SCALE = 2^224`): a stored front
entry `x` stands for `H[d] = x / 2^224`, as in §6.

The stored fronts come from `docs/reduction/scripts/RetainedTariff2752.py`,
`cases()`:

    front = early.sieve.upper(29, r, max(0, first-j-1), triple)

with `first = 6` (asserted in the script), so the first index is
`max(0, 5 - j)`, which is the natural-number subtraction `5 - j` in Lean.
`r` is the rate of `early.prices.dated(32, 29, end, j, triple)`, which is
`Recorded.firstRate e j b` (worker 11: the exact `ceil(max P / 32)` over
the window `j+1 .. j + (if b then 2 else 9)`). The flag `triple` is `b`.
A triple front has three entries; the script pads to seven with zeros,
and so does `getD d 0`.

## Lean text

```lean
import Uniform2752InteriorBandSieveUpperRef
import Uniform2752LargeFirstBook29
import Uniform2752RetainedDated
import Uniform2752RetainedConcrete
import Uniform2752MarkedExits
import Uniform2752LargeFirstTotals

namespace Uniform2752RetainedFrontSieve
open Uniform2752InteriorBandSieveUpperRef
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort

/-- `known(29)` of the sieve: the Q29 book caps. -/
abbrev K29 : Nat → Nat := Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q29.K

/-- Entry `d` of `upper(29, r, max(0, 5 - j), b)`, on the `2^-224` grid. -/
def frontNumerator (r j : Nat) (b : Bool) (d : Nat) : Nat :=
  (upperRef 29 r (5 - j) b K29).getD d 0

/-- The 612 cases. -/
theorem front_le (e j : Nat) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29)) (hj : j < 36)
    (hb : FirstCover.supported 1 j b) (d : Fin 7) :
    frontNumerator (Retained.Recorded.firstRate e j b) j b d.val ≤
      (Retained.Recorded.price e j b).front d := sorry

end Uniform2752RetainedFrontSieve
```

`(Retained.Recorded.price e j b).front d` is `Raw.front (rates e j b) d`,
the field `read fronts 225 d` (by `Raw.tariff`, `front := front`).

## Unfolding, for the consumer

* `b = true`: `upperRef` is the closed form
  `x = ceildiv (r (r-1) (r-2) SCALE) (B^3)`, entries `[0, if first = 0 then x else 0, x (2 - first)]`.
  No sieve evaluation is involved. Only `j ≥ 4` is supported, so `first ≤ 1`.
* `b = false`: `upperRef 29 r first false K29 = (sieveRef 29 r K29).getD (min first 2) []`.
  By definition `(sieveRef 29 r K).getD f [] |>.getD z 0` is the maximum over `h ≤ CUT = 7` of
  `Σ_{f' < 3, f ≤ f'} HRef 29 r (capsOf 29 K) h (7 f' + z)`, and
  `HRef = mainH + Σ_{i ≤ MAXM} ceildiv (extraRef …) (FAR · NEAR · T^i)`.
  A consumer bound of the form `bill ≤ HRef 29 r (capsOf 29 K29) h col / SCALE` for each `h`, summed over
  `f' ≥ first` at `col = 7 f' + d`, is therefore at most `frontNumerator r j false d / SCALE`.

## Certificate plan

The 612 cases are equalities in the Python. The certificate proves the
bound `≤`. The 288 cases with `b = true` are closed-form arithmetic. The 324
cases with `b = false` use 20 distinct values of `r` in 30..66, each evaluated once:

* the main part by a walk over the literal `bins(i)` rows of
  `Uniform2752InteriorBandSieveBinsLookup` with a literal gap table equal to
  `gapList` (one theorem per `i`, measured 76 s of kernel and 2.9 GB peak at `r = 30`);
* the extra part through `extra0_le … extra20_le` of
  `Uniform2752InteriorBandSieveBoundAll`, and `extra_le` with `ChOf c = []`
  for `c ∈ {8, 15, 16}`.

## The certificate

All data modules are written by `docs/reduction/scripts/RetainedFrontSieve2752.py`
(`--write DIR`). `--check` regenerates them from the checkout and compares them with `src/`.
The script reads only `Uniform2754WorkerThreeEarlySieve.py` and the column sources
`Uniform2752InteriorBandSieveColData0..16`, `ColGroups` and `ColAll`.

### Main part

* `Uniform2752RetainedFrontGaps`: the literal `gaps()` table, with `gapList_eq : gapList M e = gapOf M e`
  for `M < 34, e < 3` (through the packed `gapList_N`). It also has the shape checks of the literal
  `bins(i)` rows: keys distinct and in range, columns of each series distinct and below 21.
* `Uniform2752RetainedFrontWalk`: `partialW w q r caps i` walks the rows key by key. It keeps the running
  maximum of the levels, as the `while` loop of the Python `sieve` does. The products over `(h, col)` go
  in fields of `w` bits, field `21 h + col`.
  `partialW_eq` says that it packs `partialRef`. `partial_field` says that when the width-`0` walk (the
  sum of all fields) is below `2^w`, field `t` of the width-`w` walk is
  `partialRef q r caps i (t / 21) (t % 21)`.
* `Uniform2752RetainedFrontMain`: `mainChk` and `mainH_eq`. The check is that the width-0 walk is below
  `2^320`, and that each term of `mainH` read from the width-320 walk is the literal. From these checks for
  `i < 30`, `mainH 29 r caps h col` is the sum of the literals, where `caps29 = [289, 405, 637, 1101, 2029]`.
* `Uniform2752RetainedFrontMainR<r>`: the literals, one `decide +kernel` per `i`, and
  `mainH_tab : mainH 29 r caps29 h col = mainTab.getD (21 h + col) 0`.

### Extra part

`extra_le` of `Uniform2752InteriorBandSieveBound` bounds `extraRef q r caps i h c` by a weighted sum
`Σ x.2 · Mg q r caps i h (gL x.1) (gP x.1)` over the column groups of `ChOf c`.
`Mg` depends on the group only through its length and its menu
`dedup (gP g).map (m, g', mandatory caps29 …)`, its key. This holds at `caps29`, because the
mandatory part reads `caps.getD 0 0 = 289`. There are 15,582 groups and 2,991 keys.

* `Uniform2752RetainedFrontMenus`, `…MenusCheck0..3`, `…MenusAll`: each group's key (`kofC`) and
  each key's length and menu (`keyC`), with `grp_ok`, which says that every group of `NG = 15,582` has
  the length and menu of its key.
* `Uniform2752RetainedFrontExtra`, the generic part:
  * `rhs_eq`: the right side of `extra_le` is `Σ_k A(k) · MK … k` for a weight tree `A` passing
    `aggOK c A`.
  * `mxP_eq`: the values of one key at all `(i, h)`, `i ≤ 5`, are fields `8 i + h` of one packed
    number.
  * `extra_sum_le`: the rounded extra terms of a column, summed over `i ≤ MAXM`, are at most a literal,
    given `exChk`.
  * `extra_empty`: they are 0 for the columns `8, 15, 16`, which have no chunks.
* `Uniform2752RetainedFrontAgg0..3`: the weight trees `AW<c>` (8,032 pairs of column and key in all),
  each with `agg<c> : aggOK c AW<c> = true`. They are r-independent.
* `Uniform2752RetainedFrontExtraR<r>`: the literals `litE c` (8 entries per column), one `exChk` per
  column, and `HRef_le : HRef 29 r caps29 h col ≤ mainTab.getD (21 h + col) 0 + look h (litE col)`.

A Python check that is not part of the certificate found that the right side of `extra_le` equals the
extra part of the Python `sieve` at all 1,008 `(h, col, i)` at `r = 30`, so the bound loses nothing
there.

### Rows and cases

* `Uniform2752RetainedFrontBound`:
  * `sieve_le`: for `K` with `capsOf 29 K = caps29` and `r` among the 20 rates, entry `z` of
    sieve row `first` is at most `rowB r first z`, the maximum over `h` of the bound summed over
    `f ≥ first`.
  * `rowB_eq`: `rowB` is the literal `rowL`. The script checks that `rowL` is `sieve(29, r)` of the
    Python.
* `Uniform2752RetainedFrontSieve`: `caps_K29`, one `CaseOK` check per endpoint (the `b = true` closed
  form, or the `b = false` row entry, is at most the stored front), and `front_le` as stated above.
  It imports `Uniform2752RetainedConcrete` and `Uniform2752RetainedDated`.

### Cost, measured one file at a time with cached imports

| part | kernel | peak |
|---|---|---|
| Gaps | 128–143 s | 4.2 GB |
| Walk, Main, Extra, Menus, MenusAll | under 15 s each | under 1 GB |
| MenusCheck0..3 | 29, 37, 30, 71 s | 5.0 GB |
| Agg0..3 | 42, 38, 45, 32 s | 6.6, 4.4, 5.9, 2.2 GB |
| MainR<r>, per rate | about 125 s | 4.1 GB |
| ExtraR<r>, per rate | about 70 s | 3.9 GB |

The total is about 8 min r-independent plus about 65 min for the 20 rates. The source is about 0.6 MB
r-independent plus 1.7 MB for the 20 rates.

## Shared fast evaluator

`Uniform2752FrontSieveColumns` supplies the column and suffix sums used by
the generic and fast S1b checkers. `Uniform2752RetainedFrontSieveFast`
supplies the array accumulator and its equality with the reference
sieve suffix. The joint evaluator imports the fast supplier directly.
Its cache still uses the same accumulator, universal menu table and
suffix sum.

Measured with the import planner in `tools/build.py` on
`b3f589989ca68a78ae6d4afb5d27879095531070`, the local import closure of
`Uniform2752InteriorPairFastEval2752` goes from 6,514 to 5,836 modules.
The reduced certificate still reaches `Uniform2752S1bEvalGen2752` through
`Uniform2752HeavyInputs2752` and `Uniform2752S1bAll`. Packed savings
require a matched measurement of the combined certificate.

### Sharing the bin table computations

The cached evaluator computes the same `Rows` list as `buildBinsRows`.
The dimensions below were counted from the ranges in
`Uniform2752InteriorBandSieveBinsTab`.

* Compute the 63 aggregate columns once, using 21 columns for each of
  the 3 bands. Compute the 129 weights for index `i` once, using zero
  at each gap `g < i`.
* For each of the 34 values of `M` and each band, the gap predicate
  slices the aggregate columns at `M * 129`. Sum those slices before
  visiting each gap. The row computation slices its column at
  `(M - i) * 129`. This is the slice used by the reference row sum.
* A lookup in a mapped range returns the reference function at that
  index. For `i ≤ g`, the cached product therefore uses the same
  weight and slice as the reference. For `g < i`, the cached product
  is zero, as is the reference summand. Summing the termwise equality
  and using the same gap truncation gives equality for each column.
* The evaluator visits the same sizes, bands, and decreasing low
  indices, reads the same 288-bit fields, and makes the same
  zero-entry and empty-list decisions. Column equality gives equality
  of the entire generated list, including its ordering.
* In the verifier, keep the descending-order and count-width tests.
  Use the proven column equality to replace the reference row
  comparison on each column in the range. The materialized aggregates
  and weights each have a kernel equality to their definitions. The
  nine original band and part checks therefore give the same
  `good i rows` theorem.

Measured on the shared Mac with pinned Lean 4.33.1 and
`/usr/bin/time` in standalone probes for `i = 9`, the evaluator took
10.77 seconds wall time and 856,145,920 bytes peak RSS. The verifier
took 149.88 seconds wall time and 9,099,345,920 bytes peak RSS. The
historical literal rows for the same index took 472.76 seconds wall
time and 7,476,379,648 bytes peak RSS under the original nine checks.
The original direct evaluator was still running after 51 minutes
wall time at the comparison checkpoint. These are local measurements.

The pinned build driver compiled `Uniform2752InteriorBandSieveBinsTab` and
`Uniform2752InteriorBandSieveBinsData9` in 139.48 seconds wall time, with
25 checked cache hits. The measured module times were 59.37 and 80.09
seconds. The maximum per-process RSS in the two modules was
9,163,685,888 bytes, measured with `/usr/bin/time` on the same host.
The cached pilot proof of `rows_good` reports `propext` and `Quot.sound`.

The gap table can use the same aggregate columns. At index `3 * M + eta`,
division and remainder by 3 recover `M` and `eta` for `M < 34` and
`eta < 3`. The materialized table is checked against the cached evaluator
with `decide +kernel`, and the per-column aggregate equality identifies
each entry with `gapListN M eta`. The three original band theorems keep
their types. The production-style gap-table probe took 18.12 seconds
wall time measured with `/usr/bin/time` under pinned `tools/build.py`.
The original evaluator was still materializing the table at a CPU sample
taken after 4 minutes 29 seconds wall time.

The cached gap table also equals the literal table on bundle
`1aac672a7dab871296b68ac87e17e75f8b93ef83`. The equality passed
`decide +kernel` with zero axiom dependencies and took 14.65 seconds
wall time measured with `/usr/bin/time` under the pinned build driver.

Index 5 has 108 rectangle checks, counted from its three bands,
12 size blocks and three column blocks. These checks share the proof
wrapper in `Uniform2752InteriorBandSieveBinsData5Rows`. Each exported
rectangle theorem keeps the original Boolean comparison, and the
wrapper transports the corresponding kernel-checked cached result
through `cachedGoodRect_eq`. Summing the file sizes across the
12 check modules and the row module measured 21,487 source bytes
with individual rewrites and 11,680 bytes with the wrapper.
All 12 rectangle modules built with the pinned driver. The assembled
`Uniform2752InteriorBandSieveBinsData5.rows_good` and the shared
`checkRect` theorem report only `propext` and `Quot.sound`.
With the rectangle imports cached, the final assembly and axiom
audit took 29.44 seconds wall time measured with `/usr/bin/time`.

The pinned proof check reached the universal menu shards after four
prerequisite repairs. The sparse-walk proof uses the single surviving
summand before simplifying the sum. Its fast proof exposes array reads
and keeps the row accumulator folded through the induction. The menu
projection proof composes the existing total identities for inserting
and merging rows. The split bound qualifies its existing cap function.

The local kernel build completed the two walk modules, the universal
menu aggregation module, and the split bound. All four retain their
public statements. The full front and its consumers need a shared
queue build of this revision.

### Shared VM result and one-column shard plan

Measured by shared build queue job
`20270102T112940-Codex-Cedar-front-helpers-validpath` at
`ff9c00504b83f79d38f083815fe86ccb07dfcb55`: 101 modules built,
six failed or were skipped, peak 8,988 MiB, zero private imports.
`Uniform2752FrontSieveColumns` built with exit status 0 and 0.71 seconds
elapsed in its per-module log. Each of the three seven-column
`Uniform2752RetainedFrontUnivMenuShard` files hit the 3,600-second module
limit (exit 124; maximum RSS 1,750,916, 1,752,108 and 1,752,220 KiB for
shards 0, 1 and 2 respectively, from their per-module `/usr/bin/time` logs);
`UnivMenuAll` and
`RetainedFrontSieveFast` were skipped. The earlier estimate of 10–30 seconds
per seven-column shard in `RetainedTablesFront2752.md` is contradicted by
this measurement. There is no front-consumer kernel pass from this job.

Approach: materialize each of the 21 universal menu columns in a separate
module as `eval% computeUnivCol candidates col`, with an equality checked by
`decide +kernel`. Keep the three seven-column shard names as lightweight
aggregators of their seven column constants. The defining equation of
`computeUnivShard` maps `computeUnivCol candidates` over `List.range'`, so a
shard equality follows by expanding only the seven list constructors and
rewriting the seven column equalities. `univMenuAll_eq` and its consumers keep
their statements. The exact computation and the kernel equality for each
one-column module remain to be measured; a shorter runtime is an estimate,
not a proof or a measured result. No numerical certificate claim changes.

Measured source plan after writing the one-column modules:
`Uniform2752RetainedFrontSieveFast` has 127/1,000 source entries and
493,659/33,554,432 bytes (`python3 tools/build.py --source-size` on the
working tree). These figures do not establish that any new column passes Lean.

### One-column namespace repair

Measured on the shared VM at `b38e5b1c9bb66e1b1c6fdfc94622ce3cbf97a87c`,
job `20270102T155030-Codex-Cedar-front-col0` reused 92 modules,
failed two, and peaked at 1,666 MiB. The direct error in
`Uniform2752RetainedFrontUnivMenuCol0` is that `candidates` is not in
scope. It is defined in `Uniform2752FrontBuckets`; the importing
`Uniform2752RetainedFrontUniversalMenus` opens that namespace for its
own file, which does not open it in a downstream column file. The
subsequent `sorryAx` report is caused by that failed elaboration and
is not a proof verdict.

Approach: open only `Uniform2752FrontBuckets.candidates` in each of the
21 independent column files. This resolves the same unqualified
reference in both the `eval%` value and its kernel equality. Estimated
edit size is one import-scope line per column, with no mathematical or
theorem-statement change. A rerun of one column must pass before
estimating the cost of all 21. The full front and consumers remain open.

Measured after the selective opens with
`python3 tools/build.py --source-size`: the column-zero closure has
93/1,000 entries and 424,072/33,554,432 bytes; the full
`RetainedFrontSieveFast` closure has 127 entries and 494,865 bytes.
These are static source plans, not successful kernel checks.
