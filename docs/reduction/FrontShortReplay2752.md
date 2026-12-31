# Front short sets and interleaving replay

This implements IS from ResidualMix2752 at 2ca6c797ac on the seven
original sources at cee444f0abf4f09f2509f38dac20fcf8d441ef0a.

For j from 0 through 23 evaluate `chunkA arcsL j` as a proposed list.
Retain every kernel equality, beginning with

```lean
theorem c0 : chunkA arcsL 0 = sl0 := by decide +kernel
```

Keep `slOf`, `chunk_eq` and `shortSets_lit` unchanged. For each block
keep the original expression for `pc`. Compute the proposed columns from
the same drop and take on the executable chunk. By the corresponding
chunk equality, this is the same slice. For j from 0 through 20, filter
the slice by `colOfA arcsL p = j` in order and pair each retained path
with `profileA arcsL p`. Keep the existing 44 checks, starting with

```lean
theorem il0 : interleave (colOfA arcsL) (profileA arcsL) pc0 L0 = true := by decide +kernel
```

After consuming any prefix, each queue equals the profiled stable
filter on the unconsumed suffix. At a nonempty suffix, its head occurs
first in the selected queue. Removing it changes exactly that queue,
so the invariant holds on the tail. At the empty suffix all queues are
empty. An out-of-range column would return the empty default and fail
the head check. Thus the existing checks constrain both order and
profiles, including every terminal empty queue.

Run `python3 -I -B docs/reduction/scripts/FrontShortReplay2752.py` from
the repository root. The independent replay enumerates the chains
from the original arc list, counts the residue bits for every gap union
and compares the original lists in full, including empty columns.
It prints `24 44 42806`. The slice concatenation matches the ordered
short sets. The existing column, weight and key consumers stay intact.

| ID | Stage | Owner | Evidence | μG | Raw bytes before | Seconds |
|---|---|---|---|---|---:|---|
| IS | 2 | astra-w17 | 24 chunks and 44 blocks on cee444f0a | 0 projected | 3782888 | unmeasured |

The residual allocation is 648781 bytes after previous cuts. Raw source
savings cannot be added to the prior short-stream estimate.

The seven rewritten modules and SetReplay occupy 22,542 raw bytes
together. This includes 70 axiom reports. The 24 chunk equalities
and 44 interleaving checks still use the original kernel proof bodies.
SetsIndex imports all six SetsData modules and checks the splits.
BoundAll and Columns consume this index. No downstream proof changed.
The source comparison against the residual allocation is 626,239 bytes
before the lakefile change and packaging. No time credit is assumed.

## Constant masks on the full slices

Following InterleaveMask2752 at bd9fad5f1, the full variant rewrites
each interleave check by quickProfile_eq before kernel reduction.
The statements, slices and consumers are unchanged. The pilot modules
remain independent. Run `python3 -I -B docs/reduction/scripts/FrontQuick2752.py`
to regenerate from the pilot tip. The SHA256 of the concatenated six
SetsData files in numeric order is
`ae05ada12ee0a1bc152eddeed7c049bc02d286866dd0e68beedc0a4df509880f`.

| ID | Stage | Owner | Evidence | μG | Raw bytes | Seconds |
|---|---|---|---|---:|---|---|
| W17.IM | 2 | astra-w17 | FrontQuick2752 checks all 44 bodies | 0 | 16856 to 18396 plus shared SetReplay change | unmeasured |
