# Production and cache credits for the Owner search tape

At an Owner search boundary keep the paired inventory `c`, the exact
set `L` of hot cache cells, and the physical offer counter. Use the
existing instruction rank for well-founded recursion. A separate
block allowance for the physical trace is

```
sum_{j=1}^{2h.count-1} (capacity s j − c j)
  + 8 (70 h.count − |L|) + slots s .
```

The sums refer to the installed first-seek capacities. On the live
lazy Owner route an internal production bumps the existing inventory
slot; ordinary scans and pointer reuse do not produce a cell. This
allowance applies only if every physical tip and internal HASH is
accompanied by its inventory bump. In particular it cannot be used for
a second production list with a reset END. The exact-tape proof must
establish the local charge in every reachable case.

## Local changes

For an append at a frame `j`, use `Reserve.available` under the
pre-HASH room check to get `c j + 1 ≤ capacity s j`.
`Reserve.capKeep` leaves the capacity unchanged under an `Update`,
and `bump` changes only `c j`. Thus the first sum loses exactly
one, using `Reserve.totalChange`. For an `Update` without an
append it is unchanged by `Reserve.totalEq`. This is the same
argument as `fundsDebit` with unit charge. The root stores no list
entries, so its zero capacity contributes zero.

There are exactly `70*h.count` typed cache slots. In `Cache.Paired`
membership is equivalent to a nonzero physical validity word. A
completed cold fill inserts one element that was absent; the cache
term loses eight blocks by `Finset.card_insert_of_notMem`. Warm
reads preserve the set and cost zero. For a nested cold half, apply
the same debit to both newly filled quarters separately, then to the
half. Slots already filled by a previous branch are already in the
set. Cache credit also decreases along any inclusion. It starts at
most 35,840 (height six), strictly below the whole-address-range
bound 65,536. Cache credit does not pay for the last tip HASH, which
uses the inventory debit.

A physical owner offer has one block and its completed callback has
`slots t + 1 = slots s`. Root-menu HASH, internal HASH, and cache
fills must be classified by their local instruction and query
witnesses. Packet permission or ordinary instruction fuel alone does
not imply their composite block bound.

For each known subtrace use `GoodBlocks`, and add its exact block
charge to the credits at the next boundary. On a continuing route
that sum is at most the credits at the current boundary. Compose
with the recursive receipt using `GoodBlocks.trans`. The same
inequality with a nonnegative residual only needs to bound the
observed subtrace at a terminal branch. In particular do not charge
a final offer twice. Success and exhaustion return without a further
HASH.

## Initial arithmetic

The exact site sums for widths 16, 32, and 64 are 54,916, 56,420,
and 63,620. The indexed cache cardinalities are 1,120, 2,240, and
4,480, so the respective block credits are 8,960, 17,920, and 35,840.
With the initial 1,150,000 offers and the fixed build plus 97, the
sums are 1,994,116, 2,018,411, and 2,056,850. These figures are
conditional on the physical local debit proof and the installed
capacity correspondence. No probability statement is made here.
