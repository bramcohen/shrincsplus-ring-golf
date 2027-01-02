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

## Selective green-base front pilot

Approach: carry the shared front accumulator, the column/suffix helper,
and the universal menu column split from `bramcohen/cedar-front-cache-rebased`
at `b38e5b1c9bb66e1b1c6fdfc94622ce3cbf97a87c` onto green base
`309123b2b06c5275088acba98cb81a3dffbef1b3`. The port selects the
front-specific proof modules and leaves the green base's literal
`InteriorBandSieveBinsData` rows in place. The older branch's cached row
computation and data-five wrapper are separate experiments; replacing the
green literal rows would create a new build obligation for this pilot.

The prior shared VM job
`20270102T112940-Codex-Cedar-front-helpers-validpath` measured 101 built
modules, six failed or skipped, and 8,988 MiB peak on the older branch at
`ff9c00504b83f79d38f083815fe86ccb07dfcb55`. The three seven-column
universal menu shards each timed out at 3,600 seconds with maximum RSS
1,750,916, 1,752,108, and 1,752,220 KiB in their per-module logs.
`Uniform2752FrontSieveColumns` itself passed in 0.71 seconds. These are
measurements on that exact older SHA, not verdicts on the green port.

The worked replacement is definitionally finite. Each new column module
materializes `computeUnivCol candidates col` with `eval%` and checks its
equality with `decide +kernel`. Each of the three original shard names is
the list of its seven column constants. Expanding `computeUnivShard` and
rewriting those seven equalities yields the original shard statement.
The full `univMenuAll_eq` and downstream front evaluator retain their
statements. Estimated outcome: one-column computations should avoid the
old shard timeout; their runtime and memory remain unmeasured until the
queued one-column VM pilot completes. No numerical front bound follows
from the static port alone.

Measured in the green port working tree with
`python3 tools/build.py --source-size Uniform2752RetainedFrontSieveFast`:
113/1,000 source entries, 5,462,918/33,554,432 bytes total, and 301,448
bytes in its largest file. The larger byte count than the older branch's
493,659-byte plan includes the green base's literal row modules. Measured
with `python3 tools/buildable.py --check-globs`: 29,995 entries and a
passing glob check after regenerating both lakefile lists. These are
source-plan checks, not a Lean build. The one-column kernel equality,
front consumer, and final certificate remain open.

The older branch's first single-column VM probe at
`b38e5b1c9bb66e1b1c6fdfc94622ce3cbf97a87c` failed directly because
`candidates` was not in scope in the new file. The job reused 92 modules,
failed two, and peaked at 1,666 MiB; the ensuing `sorryAx` report came
from the failed elaboration. `candidates` belongs to
`Uniform2752FrontBuckets`, whose `open` in `UniversalMenus` does not
carry into imported column modules. The green port applies the same
one-line selective open to each of its 21 columns. This is a namespace
repair only; the column theorem statements and evaluations remain
unchanged. The repaired column still needs a shared VM build.

Measured after the repair with `python3 tools/build.py --source-size`:
column zero has 79/1,000 entries and 5,393,007/33,554,432 bytes; the
full `RetainedFrontSieveFast` closure has 113 entries and 5,463,800
bytes. The green literal rows account for most of these bytes. Both
measurements are static source plans, not kernel results.
