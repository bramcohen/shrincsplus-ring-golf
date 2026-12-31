# Three whole-file bypasses in the residual graph

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.T15 | 2 | astra-w22 | high | Outside · 13 | 0 | −15000 | −9.72 |
| W22.T16 | 2 | astra-w22 | high | Ranks · 2 | 0 | −2500 | −0.08 |
| W22.T17 | 2 | astra-w22 | high | Final · 4 | 0 | −7000 | −7.76 |

These rows use the WB364 launch price, deducting 3 user and
6.40 system seconds separately per timed file before pricing the
removed bodies. No launch or untimed credit. They replace the
corresponding work only if the modules are still in the package.
The older 5.76 model gives 41.49, 6.75 and 22.32 CPU seconds
respectively. The byte targets reserve over half of the raw net
for existing source reductions and changed caller headers.
Reprice the final bundle after edits.

## Exact choices

* Under Uniform2754OutsideTriple remove OwnerMark, Unified,
  FivePins, ExceptionSynthetic, ExceptionSkip, ExceptionRight,
  ExceptionAny, Finish, ExceptionTagged, DepleteLocal,
  LoadBandSynthetic, ExceptionUnion and ExceptionLoad.
  Rewire Ledger and OwnerCascade. Keep TierCost and Join.
* Under Uniform2754ChainRadiusProof remove Ask and Split.
  Rewire Receipt. Keep Integer, Forward and the ten-menu proofs.
* Under Uniform2752FinalP remove TopOffsetAPinned5713,
  TopOffsetAPinned, WitnessOffsetAPinnedTrue and DiagColumn.
  Rewire TopPoint36, WitnessOffsetAPinnedSTrue, its LP and
  its UA variant. Do not remove those latter witnesses.

For a deleted module recursively replace each edge to it by
edges to its surviving prerequisites. In dependency order this
is the union of the frontiers of the prerequisites, while a
surviving module has itself as frontier. Every path through
deleted vertices between consecutive retained vertices thus
becomes one edge, and every such edge expands to an old path.
Retained reach and acyclicity follow. Preserve the first
occurrence when deduplicating the expanded list. Check actual
order-sensitive imports separately.

## Evidence and limits

Run `python3 -I -B docs/reduction/scripts/NonceTimeBypass2752.py JOBS MANIFEST BUILDS WholeBundles2752.py`
with the inputs of WholeBundles2752 at 424231ae0 and its
unaltered script. The script checks the digest and runs the WB
inventory without writing plans. Its 12052 nodes become 12054
after the two table splits, with 24341 directed edges.

The search checks 633 module names including every known
transitive client on this graph. For each of the 19 modules,
collect top-level declaration names and look for their spelling
anywhere in surviving clients. Check the three sets independently.
All 41 names pass. Source bytes match the S sizes for the 19.
Use the original S text at cae8a714ff and WB object choices
elsewhere. Four transitive clients differ from S sizes, namely
FinalPTopPoint36Records, FinalPTopPoint36StoreLP, FinalPTops2752
and FinalPTopsAvg under Uniform2752. Include alternate WB text
where available. Recheck actual redirected files before merging.

Raw bytes removed are 33594, 5940 and 17095. New import lines
cost at most 1324, 80 and 597 B in the simple one-line model,
without credit for old lines. Only four Outside names are
untimed. The token test is conservative about unrelated identical
spellings but cannot rule out automated proof search, implicit
dependencies, unknown supplier edges or future declarations.
Queue validation of the seven clients and final closure remains
necessary. No Lean result is claimed.
