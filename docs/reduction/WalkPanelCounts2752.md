# Pricing Walk panel choices for the trade review

For these panel-only variations start with the 6/5 rank
upper and the hot cap of one. Do not add their costs to the
separate [clipped price](WalkPriceFold2752.md) calculation
without a combined replay. [WalkFrontPools](WalkFrontPools2752.md)
gives the positive argument and driver. Use its scripts tree.

    python3 -I -B docs/reduction/scripts/WalkFrontPools2752.py "$tree/docs/reduction/scripts" 22 6,0 5,0 7,0

The rank and hot changes alone cost 10727320070 billionths
of one μG at load 22. The following rows use mode zero.

| cutoff | panels of 732 | three-width total | excess over installed | increase vs rank/hot |
|---:|---:|---:|---:|---:|
| 6 | 211 | 10767649324 | 115701056 | 40329254 |
| 5 | 178 | 10793900057 | 141951789 | 66579987 |
| 7 | 247 | 10733063548 | 81115280 | 5743478 |

Using the cached load input, SHA-256 of the three numerical
reporting lines with LF is
`b9477124e494db4b0d08eac2efc79c0e81cb64cf73886c8ab4f3e080ad086601`
and the panel count lines have SHA-256
`c95f5bacb7748f835b019a24ab874764eba8ceee7de54e3bf29f08acb0bb38a3`.

## Structural model

Before removing zero panels, for fixed c,d there are
2^(3−d) upper masks. The due count r ranges from zero to
min(d+1, floor(c/2)). Indeed the d lower mask bits and the
off bit supply all possible paid positions. For each r allow
c+1−r values of s. At and above the cutoff there are instead
two values of the cold selector times two radii, with a total
of 4c+2 choices including s. No count here infers a positive
entry from a feasible index.

For each (panel,s,p) with p≤25 put n=q−c−minimum where
minimum is the minimum front degree from HighWalk. There are
choose(n−p+2,2) choices of D,l by D≥minimum, l≥0 and
D+l≤q−c−p. There is one late lane at zero and two at p>0.
The count omits hot evaluation, inputs and prefix propagation.

    python3 -I -B docs/reduction/scripts/WalkPanelCounts2752.py

| cutoff | groups | including s | fee sites |
|---:|---:|---:|---:|
| none | 14394 | 156060 | 78347969 |
| 7 | 5535 | 32063 | 34013714 |
| 6 | 4779 | 27527 | 28271570 |
| 5 | 4053 | 23765 | 22926965 |

SHA-256 of stdout with LF is
`1a81699ba132f901ecfae7e7b51b812b4972059a790e4f3a3da3489a2730a995`.
At 5 μs per site per pass just for reading and applying a
computed fee, two passes save an estimated 443, 501 and
554 seconds respectively. At 23 times the observed increment
at load 22 the planning prices round up to 0.14, 0.93 and
1.54 μG. This is a sensitivity estimate, not an upper bound.
Allow 25000 extra bytes for the comparison and regrouping.
This loop is outside the broad rank estimate of
[LowBillTrades](LowBillTrades2752.md). These three choices
are mutually exclusive. The high-load arithmetic and the
actual checker budget need independent validation.
