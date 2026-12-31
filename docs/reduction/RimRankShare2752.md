# One certified rank book for both degree ranges

At 315d20a4c use Reduced.stripe for Reduced.book as well.
Keep the accessor and the book type unchanged. Remove the
Bank definitions from ReducedRank0 through 3, ReducedBank4
through 7 and the dispatch body from ReducedBook. Keep the
Stripe dispatch. The reference check concerns the projected
route using Rank0 through 3 in place of Bank0 through 3.

## Equality

For every B,C : Book, pattern p and natural c,f,i,

    getK B p c f i = getK C p c f i.

This is book_agree in ShrinkRankRows2752 by transitivity of
getK_eq through kernel. No equality of stored records is needed.
In particular the width and shifted offset may change together.
For consumers that sum reads or assemble chunks, substitute
pointwise under the finite sums. Rerun every closed check with
the chosen book. There is no change to the mathematical kernel.

There is also no loss of fast-path coverage. The two dispatch
trees have identical branching strings and each of their 572
corresponding leaves selects the same frontPattern. The stripe
record has n larger by exactly four. The guard on length and
pattern is identical and c+f≤n implies c+f≤n+4.
This does not guarantee unchanged evaluation time.

## Share the record proof

In the six ReducedPacked files retain the existing evaluation
of makeRows p n, meaning rankRows (quickRanks (frontPattern p)) n.
Use a single constructor cert taking p,n,the computed list v
and the closed premise

    test (quickRanks (frontPattern p)) ⟨frontPattern p,n,v⟩ = true.

Its result is the record with proof sound (quickRanks_eq _)
applied to that premise. Keep one kernel decision per stripe
record. Do not replace the test by a digest. Keep the named
bStripe definitions so the surviving dispatch is unchanged.

## Inventory

Run `python3 -I -B docs/reduction/scripts/RimRankShare2752.py`.
Output SHA256
`9f007475ab7ded509ddfd754c205ad19ccb3619affd1e4935909823d94af169b`.

| Change | Old B | Replacement B | Saved B | Estimated Δ s |
|---|---:|---:|---:|---:|
| Drop smaller records and dispatch | 126573+19989 | 6000 | 140562 | +30 |
| Share stripe constructor | 130308 | 43418+8000 | 78890 | 0 |

Both rows exclude imports, options, namespace commands and
comments. G9.3 neutral 0 μG, −219452 B together. No overlap
with S1–11 or the Fusion, End and Scale families in SourceStructure.
Low proof risk and medium time risk. The +30 s is a sensitivity
allowance for a million wider field reads at 30 extra μs each,
with no time credit for deleting the smaller checks. Profile
a consumer before adopting. If bytes can buy time retain the
smaller dispatcher only if it measures faster end to end.
