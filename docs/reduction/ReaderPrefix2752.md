# Sharing successive Product prefixes within each offer slice

W21.64 follows W21.63 at 09c8de377. Keep the order of offers,
the order of first occurrence during Fuse, and the 32-offer
cuts. Only the four weighted subtotals are shared. Pay, empty
groups, the short constant calculation, guard comparisons,
metadata and successor checks remain local to their original
rows. In particular, equality of offers is unnecessary.

## Invariant

Fix the bank, batch, stage and cell. Each live nonconstant
merged term has a tag consisting of the cell position, shape,
k, d, m, role, older, first split, shift and merged weight.
The split interval is a function of k,d. The bundle depends
on the fixed context and the tag, since h,w enter the arithmetic
only via the offer. The step adds weight times that bundle to
the subtotal selected by shift. Use four zero initial values.
The contribution of pay must be added to subtotal zero **after**
this fold. Moving the addition there is valid by associativity
and commutativity in each Nat coordinate, before masks or rounding.

~~~lean
theorem prefix_resume {α σ : Type} (f : σ → α → σ) (z c : σ)
    (old xs : List α) (n : ℕ)
    (same : old.take n = xs.take n)
    (hc : c = (old.take n).foldl f z) :
    (xs.drop n).foldl f c = xs.foldl f z
~~~

Substitute hc and rewrite by same. Use List.foldl_append in
reverse on the left, then List.take_append_drop. No positivity,
injectivity of the encoding or subtraction is involved.

For each position r starting at one retain the tag and the
fold through r. Walk the two lists together until the first
mismatch or exhaustion. At a hit, equality of takes extends
by one by appending the matching singleton. Thus the stored
value is also the new fold through r. On a miss compute the
next fold by one step, and continue directly to the end.
Do not resume hits after a mismatch. Induct on positions for
the new retained list, then on rows for the entire slice,
using prefix_resume for the final output. With no predecessor,
or an empty common prefix, resume at zero. Reset on every cut.
The full bound used by PC still applies because the resulting
subtotals are identical. In particular the positive-shift
masks must be applied after the suffix has been added.

## Replay

From the interval script in ReaderSplitInterval2752 with its
original report, run

~~~sh
python3 -I -B docs/reduction/scripts/ReaderPrefix2752.py < "$scratch/interval.py" > "$scratch/prefix.py"
python3 -I -B "$scratch/prefix.py" "$rows"
python3 -I -B docs/reduction/scripts/ReaderPrefixCuts2752.py
~~~

The generated program has SHA-256
1b2ce4abf1397e0d714bda07e7ad83caf30b7a9fea21844d9f63b8063601705f.
The independent count uses the original five-field edges.
Of 868010 live panel steps, there are 755021 distinct nonempty
prefixes across the fixed contexts. Every new prefix must be
evaluated at least once in a prefix-only scheme with fixed
term order. Even keeping just the preceding row reaches this
bound without cuts, saving 112989 steps. Thus permuting whole
rows cannot improve that uncut count. Resetting every 32 offers
still saves 109546 steps over 24530 rows. With no cuts, the
scan made 177444 tag comparisons. Cuts can only reduce this.

The clipped replay executed 758464 steps. The saved steps
cover 265706 split contributions. The maximum sum of bit
lengths of the retained four-tuples in one row was 5350310,
excluding tags and storage overhead. This is a payload count,
not a memory bound on kernel reduction. All 33 computed rows
matched, giving the original 84-row totals 28079.496725589,
9623.986783155 and 7034.283003746 μG. Output digest with LF
39a759ed29969632692c7a99f07e410857ecbe855cd64efe8f5db5865e471859.

## Incremental price

Allow 14000 B for the scan, invariant and reset inside the same
offer cuts. No new receipts. Using the same half of the PC
weighted budget as W21.62, but disjoint nonconstant steps,
6270.80 × 0.5 × 109546 / 1324128 gives 259.39 CPU seconds.
Reserve 109.39 seconds for comparisons, retained folds and
integration. Net sensitivity −150 CPU seconds, 0 μG.
No Lean timing credit is established. At zero displacement
the overhead costs 109.39 seconds. Check both peak memory and
time on a full paired block before choosing this route.
