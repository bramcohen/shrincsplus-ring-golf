# Return tables and directions at the heavy split

Arithmetic pass for TradeRanks2752 at b53e92337. The script there
orders spend scenarios and handles zero prices separately. The
check below extends the comparison to buying μG. No change to the
proof or security budget is assumed.

## Independent checks

I read the displayed cells as decimals after deleting thousands
separators. For each of the two paid tables I checked all 16 ratios
by division before rounding to two places, nonincreasing exact
order and equality of the price, time and byte inputs by ID across
tables. The 28 free entries have nonincreasing byte savings. For
each included census flag take its price and negate both resource
deltas to obtain the table inputs. Keep a missing time unknown.
The ten S entries sum to 8203072, leaving 44301040 B, hence
10746608 B excess over 32 MiB. The V numbers are the CPU
sensitivities of NonceVerifierTime. They overlap the broader
projection in NonceVerifierCone at 3d0792965.

The H prices at b2173cee2 use increments over 5284316 ticks.
The six positive differences are 1038, 10331, 50810, 102082,
517052 and 1873543. Division by 1048576 and upward rounding
to six decimal places gives the quoted prices. H13 uses the exact
36688 ticks. The split surcharge uses 1547711 relative to the
tight split, distinct from the saving on the old ledger.
With the selected 287 brackets and the endpoint 20 change, the
heavy expression is 710.30996867047… and lies below 710.310.

For W7 the charge difference is 114388820784 − 113464697411
in billionths. The additional terminal saving is 44334255
sites times ten microseconds. Thus the table value with rounded
broad saving is 63687.34255 s. If updating to LowBillROI at
06c5aa641, use 63243.93168 + 443.34255 = 63687.27423 s.
The three prices sum to 1132.373148352 before correction.
This checks accounting only, conditional on the shared comparison.

## Search from a specified baseline

Represent an option by its family, old and new choice, exact signed
price delta, and signed savings in bytes and seconds. Direction
is buy for a negative price delta, spend otherwise, including
spend zero for a neutral change. Always compute the price from
the selected baseline. In particular negating a rounded-up spend
price can overstate a purchase. Use exact ticks or round bought
credit down. A return ranking relative to 624 does not provide
a purchase when the selected state is already 624.

For each permitted baseline enumerate each family's moves from
its current choice. For each buy, pair it with each spend in
another family with compatible witnesses and common resource
scope. Recompute the total when proofs or interpreters are shared.
Keep candidates with nonpositive net price, nonnegative savings
on both measured axes and one strict gain. With a missing cost
record an unresolved comparison. Retain only undominated triples
of price, byte and time savings. Alternatives in one family are
compared directly. For instance H287 to H345 uses the difference
of the two rows and pays the interpreter allowance only once.

Take a baseline with the tight split, both front endpoints and
287 brackets. The following are alternative changes from it.

| Move | Direction | Ticks paid | Saved B | Saved s |
|---|---|---:|---:|---:|
| 287 to 345 | buy | −40479 | 0 | −121 |
| 287 to 435 | buy | −49772 | 0 | −309 |
| Restore 565 from 287 | buy | −50810 | 0 | −580 |
| Delete endpoint 20 | spend | 3 | 268230 | 1170 |
| Delete endpoint 13 | spend | 36688 | 265119 | 1170 |

The first purchase plus deletion of 20 buys 40476 ticks,
or 0.038600921630859375 μG, **and** saves 1049 s and 268230 B.
The same purchase with deletion of 13 buys 3791 ticks and saves
1049 s and 265119 B, so is dominated. The other two purchases
paired with deletion of 20 save 861 and 590 seconds and buy
49769 and 50807 ticks respectively at the same byte gain.
These sums use the independent sweep and front terms in the
heavy expression and assume both checks of the new brackets.
Deleting 20 alone would save another 121 s compared to the
first pair if three ticks of slack are available. None of these
options creates that price credit relative to the original
624-bracket design. In particular one cannot delete 20 twice
after selecting the proposed heavy configuration.
