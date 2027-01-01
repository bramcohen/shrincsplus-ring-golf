# Buying and spending within the heavy allowance

Use HeavyTrades2752 at b2173cee2 on bramcohen/astra-w20-census.
[ReaderTradePairs2752.py](scripts/ReaderTradePairs2752.py) enumerates
the four menus there. Run with python3 -I -B. Each tick is 2⁻²⁰ μG.
A buy decreases ticks, a spend increases them. Zero-price resource
changes are outside this search. The section 4 AtPair option is such
a change and contributes no credit to the heavy bound.

For each starting row replace exactly two distinct coordinates, one
buy and one spend. Compare final minus initial ticks, bytes and
two-pass scenario seconds. Keep all three nonpositive with at least
one strict improvement. Print the nondominated results among those
pairs for that starting row. Equal costs survive. The four nested
choices exhaust the Cartesian product, so filtering by the changed
coordinates tests each possible pair once. This says nothing about
other menus or portfolios of three or more changes.

Use coordinates (split, deleted endpoint, sweep count, raised cuts).
Zero means no deletion or no raised cuts. The split choices old,
ledger and tight cost 399800267, 399779025 and 398252556 ticks.
Old includes the 21242 middle spill separately. Ledger uses the
existing split with that spill absorbed. Tight uses the same split
with 388974387 early and 9256927 + 21242 middle. Only going from
old to either split adds the 60 s selection estimate. No extra
unique rate is needed. The sweep interpreter reserves 4096 B once
for any count below 624. Endpoint and raised-cut alternatives are
totals within each menu.

|Start|Qualifying pairs|Buy (ticks)|Spend (ticks)|Net ticks|Δ B|Δ s|
|---|---:|---|---|---:|---:|---:|
|A (old,0,624,0)|4|tight 1547711|delete 20 for 3|−1547708|−268230|−1110|
|B (ledger,0,624,0)|4|tight 1526469|delete 20 for 3|−1526466|−268230|−1170|
|C (tight,20,287,0)|0|—|—|—|—|—|
|D (tight,20,287,4)|1|restore cuts 742482|sweep 221 for 466242|−276240|0|−89|
|E (tight,0,287,0)|8|sweep 624 for 50810|delete 20 for 3|−50807|−272326|−467|
|E||sweep 565 for 50810|delete 20 for 3|−50807|−268230|−590|
|E||sweep 435 for 49772|delete 20 for 3|−49769|−268230|−861|
|E||sweep 345 for 40479|delete 20 for 3|−40476|−268230|−1049|

A and B reach the same result. Use at most one comparison. For
the joint early and middle bound, split (3,5] as before. In the
tight sum zero the discarded terms for (13,20] and (20,33].
Nonnegativity preserves its upper bound. Insert (13,33] with
ceilings of 1603694/1000000 and 1821/1000000 ticks separately,
adding 2 early and 1 middle. The split terms are untouched. The
middle spill is added once. This requires checking the retained
sum with the omitted terms padded by zero and certifying the
replacement. Removing 13 as well would invalidate the partition.

Sweep and projected estimates enter separate summands in large_rows.
For D restore the original nine-load calculation at a cost of 48 s
and change the sweep sum from 5335126 to 5801368 ticks, saving
840 − 703 = 137 s. Both schedules use the interpreter. Thus the
final bill is 109 × 4002 / 4379 plus
(398252556 + 3 + 5801368 + 236771465) / 1048576 μG, below 710.755 μG.
Every initial bill passes the exact 713.58 μG comparison, so all
accepted changes preserve it. D gives no additional saving over C.

These are conditional estimates. Charge any extra wiring against
the displayed headroom. The byte saving for endpoint 20 requires
retiring all six rate blobs. The 1170 s credit requires eliminating
their work. For example A stays ahead in time only if the actual
selection overhead is smaller than the avoided work. D has zero
byte headroom. No peak-memory improvement or kernel speed is assumed.
