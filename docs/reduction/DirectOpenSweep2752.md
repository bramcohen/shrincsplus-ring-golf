# Open direct columns from six entrants at every load

Use [DirectOpenRanks](DirectOpenRanks2752.md) with h=6,
T=0, C=0. In first_two change the **second** block only.
In the four subsequent positive transitions change the same
paired table. In each changed entry c≤q and n≤min(c,25),
so preparing one table at q=28 supplies precisely the entries
of the individual load's table. Do not change either mask
book or the terminal table.

## Certificate target

For q=t.val+1 in [3,28] let N' be evaluate with those
substitutions. Define D(t)=ceil(10^6 N'/2^512), zero for
q below three. The coefficient inequalities and monotonicity
of the integer ceilings give N≤N' separately at each load.
Use [DirectGroupedTransfer](DirectGroupedTransfer2752.md)
through the source comparison

    zeroNat t · 2^512 ≤ N · directDen t.

Then multiply by 10^6, use 10^6 N' ≤ D(t) · 2^512 and
cancel 2^512. This proves exactly the first input of
[RetainSharedBudget](RetainSharedBudget2752.md). An increase
of D over pairTicks is allowed here. This does not validate
the modified upper against the old directLimit.

## Replay

    python3 -I -B docs/reduction/scripts/DirectOpenSweep2752.py

SHA-256 of the 26 output lines including LF is
`94637c1d86d553bfc19031712d9bc7f47166e328e5049e392ccceed6fc2d4bc0`. The trial
reused the same books, terminal table and load-22 evaluation
as the earlier experiments.

The sum is 1016601808, an increase of 28091 millionths of
one μG. The largest increase is 4038 at q=27. With the
installed Walk sum including the small payments we obtain

    1016.601808 + 114.847216979 = 1131.449024979 μG.

This leaves **4.550975021 μG** at the unchanged retained
budget after accounting for the separate 0.123 correction.
Use +0.028091 μG in place of the provisional +0.1 at
[LowBillTrades](LowBillTrades2752.md). Keep its estimated
168 seconds saved and 20000 extra bytes. The estimate
requires implementing the diagonal substitution. The driver
itself retains separate t iterations for ease of comparison.
This replay supplies numerical targets for the paper bounds.
The kernel comparisons and resource gate remain open.
