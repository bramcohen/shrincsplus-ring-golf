# Direct mask pooling at load 22

Keep the C=7 paired prefix of [DirectZeroLate](DirectZeroLate2752.md).
Its three-width price here is 87258352 millionths of a μG.
For K<5 and h<6 the ordinary grouped calculation retains fine
fees, using restricted maxima at the high degrees indicated in
[DirectGroupedTransfer](DirectGroupedTransfer2752.md).
This trial broadens those coefficient maxima in the fine case.

For front pooling take maxima by mask cardinality at fixed K
after prepare, separately in the two regions. For ordinary rear
pooling do the same by cardinality, leaving the two isolated
masks with their original count keys. For isolated pooling
also maximize over counts for each isolated mask separately.
The unit rear is its own group throughout. Leave the original
coarse front and rear in use outside the fine cells.

Every replacement increases the affected input coefficients
weakly. All antidiagonal weights, assignment factors, ceilings
and left and right coefficients are nonnegative or monotone
as appropriate. Consequently the same positive contraction gives
an upper price. One may choose a different policy at each K.
Indeed N is a sum with fixed K outside all affected operations.
Even the ceiling on the final price is unnecessary until the
unchanged and changed contributions have been recombined.

    python3 -I -B docs/reduction/scripts/DirectMaskTrades2752.py

All entries in the table are millionths of a μG. The last
five columns are the increases from applying the corresponding
policy **only** at that K, rounded up individually. The total
uses the unrounded changes at all five K before taking one
ceiling. The driver uses the same formulas and separation as
the experiment with cached fee tables.

| pooled | total | K=0 | K=1 | K=2 | K=3 | K=4 |
|---|---:|---:|---:|---:|---:|---:|
| front and both rear types | 194697981 | 10477 | 59918083 | 42340749 | 4929825 | 240497 |
| front and ordinary rear | 182586546 | 10458 | 51568508 | 38938546 | 4586955 | 223729 |
| front only | 147149677 | 0 | 25510458 | 30313849 | 3872808 | 194212 |
| ordinary rear only | 108008325 | 10458 | 15885834 | 4442776 | 392367 | 18540 |

SHA-256 of the four driver lines with LF is
`5eeb86315c1655eff13c0c3f802bd87a817eb509c4ef610ab4d0209cc6c1dd60`.
In particular any of the four uniform options consumes more
than the retained slack of 4.579066021 μG at this load alone.
That comparison does not rule out use of other low-bill room.
The middle two K columns at 1 and 2 dominate the cost. For a
small budget the K=4 ordinary-rear option merits consideration
only if its implementation can share enough work to offset
another branch. The [ticket mixture](DirectTicketMixture2752.md)
does not require these uniform maxima or a new K branch.
