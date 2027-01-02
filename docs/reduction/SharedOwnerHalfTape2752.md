# Exact cache charge through a nested Owner half fill

A cold half starts from a paired hot set `L` in both executions.
The two quarter probes may fill either, both, or neither quarter.
Each already-paid quarter uses zero blocks. Each newly filled
quarter uses eight and inserts exactly its own slot.

Compose the quarter receipts of `QuarterPath.pairedBlocks` at
the actual returned state of the first quarter. If the intermediate
and final hot sets are `N` and `M` and the two charges are `f`
and `g`, their equations are

```
cacheCredit N + f = cacheCredit L
cacheCredit M + g = cacheCredit N
```

They give `cacheCredit M + (f + g) = cacheCredit L`. The
resulting left and right query tapes each use `f + g` blocks by
`GoodBlocks.trans`. Keep the two necessary quarter links and the
fact that the half remains cold, as in `HalfPath.linkBoth`.

The half's own join preparation is an ordinary run of 11
instructions. It sets the two quarter operands for the same eight
block `Chain.runBlocks`. The joined segment therefore costs
eight, with the same payload and exit as `HalfPath.call`.
The fill inserts the half slot into `M`, losing eight more
cache blocks by `Cache.blockCredit_consume`. The nine
ordinary entry instructions contribute zero. Thus the exact
full-half charge `f + g + 8` is the drop of the cache credit from
the initial set to the set after the insertion. The projected
cycle-budget path uses the same endpoints and permission.
