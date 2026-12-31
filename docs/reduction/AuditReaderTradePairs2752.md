# Independent check of the two-direction heavy table

Conditional pass for the heavy pair search of TradeRanks2752 at
f23bfffee and the H287 transfer in HeavyBuy2752 at a4d6e6833.
The input row caps, masks and resource estimates are taken as
given. This check does not reprice the underlying rows.

## Fixed-baseline search

At fixed buy, subtract one endpoint price, either 3 or 36688,
from the integer gain. Subtract the buy time from 1170 and take
the endpoint byte saving. Recomputing gives these rows.

| Buy | Gain | Added s | Left after deleting 20 | Left after deleting 13 | Saved s |
|---|---:|---:|---:|---:|---:|
| Tight split from unsplit | 1547711 | 60 | 1547708 | 1511023 | 1110 |
| 287 to 345 | 40479 | 121 | 40476 | 3791 | 1049 |
| 287 to 435 | 49772 | 309 | 49769 | 13084 | 861 |
| 287 to 565 | 50810 | 580 | 50807 | 14122 | 590 |

The two byte savings are 268230 and 265119 respectively. These
are all eight passing heavy pairs for the declared compatibility
sets. A split buy with any changed sweep costs 4096 extra bytes.
Its projected-cut option saves 48 seconds against 60 added. Each
sweep buy has at most 50810 ticks, too small to cover either
742482 or 1547711. The first row has a different starting point
from the other three. At the ledger split, only 1526469 ticks can
be recovered by removing unused allowance. Treat that credit
separately.

## Transfer of a local insertion across two schedules

Use exact rationals after weighting each row. Here is an
integer statement that avoids computing any new floor of a
difference. Let x,y be old costs before and after the insertion,
and u,v the corresponding costs on the new background. Use the
following declaration with the integer ceiling notation.

~~~lean
theorem transfer_insert (x y u v : ℚ) (same : x + v = y + u) :
    ⌈x⌉ - ⌈y⌉ - 1 ≤ ⌈u⌉ - ⌈v⌉
~~~

Indeed x ≤ ⌈x⌉ < x+1 and likewise for the others. Thus
⌈x⌉+⌈v⌉ < x+v+2 = y+u+2 ≤ ⌈y⌉+⌈u⌉+2.
Cast the strict inequality back to integers and use discreteness.
The one tick is sharp. Take x = 11/10, y = 1, u = 1, v = 9/10.
The two savings are 1 and 0. For a simultaneous set of local
changes within a single row, compare its combined insertion
against the original by this same lemma once, provided its
combined rounded saving is available. Across rows sum the
inequalities. Rows identical to the original background need
no debit.

In the H287 application, mask 0xbf preserves the consecutive
endpoints 3 and 5. In both schedules only the contribution
with tariff 5 and predecessor 3 is replaced by the contributions
with tariffs 4 and 5 and predecessors 3 and 4 respectively.
All evaluations use the same row weight, directed rounding
and spill. Cancelling the unaffected terms within each schedule
gives same exactly. This argument uses equality of the computed
local contributions, stronger than both merely being valid
upper bounds. If either neighboring endpoint is absent, require
a fresh local calculation before crediting the buy.

Against tight 624 with the same split, H287 plus deleting 20
costs 50813 ticks. With B4one this leaves 141788−1−50813 =
90974 ticks recovered. With B4eight it leaves 270817−8−50813 =
219996 ticks recovered. The modeled savings are 1870 and 1856
seconds, both saving 268230−4096−1024 = 263110 bytes. These
are alternative packages conditional on the stated masks,
directed evaluations and deletion being available. No credit
for a sweep reversal from the first table is included.
