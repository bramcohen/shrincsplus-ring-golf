# Sharing late rows by increasing tags

## Approach

For the 2,752-byte [alternate pages](LateDirectInterleave.md), keep the
same loads, positive rate bounds, price branches and page placement.
At a fixed load let M be a threshold. For a noninitial fine call with
k+x+y+z ≥ M, set the tag of each nonempty cohort to 2, except for the
z tag at ages one and two. Keep tags on empty cohorts unchanged.
For such a call at age two and block at most B, also replace z by
n−k−x−y. Call the resulting map L. The count replacement comes last.
L is idempotent since the sum can only increase and this replacement
leaves all tested tags alone.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_tags.py`.
The [script](scripts/late_direct_tags.py) takes M = 6 for n ≤ 11,
7 for 12 through 16 and 25 through 28, and 8 elsewhere. B = 5 for
n = 20 and 7 elsewhere. Round stored charges to 12 significant bits
and retain ordinary grid rounding in the other rows.

The 66 openings pass. The smallest margin is 2,216 ppm at load
18. The high direct cost is 671,148,591 ticks. Including low direct
16,334,585, projected 89,609,654 and incomplete 384,789,314 gives
1,161,882,144, leaving 37,688,800 ticks. The replay visits 570,227
fine states, counting a reconstructed state once per block and width
used. Of the 343,102 stored charges, some are pool entries. With
6,305 shared keys and 366,350 fine slots the estimate is 1,969,529 hex
digits. Allow 48 header bits per nonempty group and 19 bits per slot.
The estimate excludes Lean source overhead and padding between chunks.

At load 20, extending B to 7 gave a worst ratio of 1.001006.
Maximizing all tags without the threshold gave a ratio above 9 even
without increasing z. Each comparison uses the largest of the three
opening ratios at this load.

## Math for the proof

Use the true width-shared recurrence with the chosen invoices as
reference. Induct backwards on the block. At equal counts and age,
increasing any tags in the range 0 through 2 cannot decrease a charge.

* In the fine rate list, raising a tag increases or preserves both
  components of the corresponding band. At cohort two the first
  component jumps from zero to 4h at tag 2, where h = D/2048.
  Products of the linear factors have nonnegative coefficients.
* The depth and successor counts are unchanged. A carried tag is
  copied or cleared by a condition on the counts. The new first tag
  is fixed by the output channel. Thus the induction hypothesis gives
  larger or equal gains. The pooled suffix does not depend on tags.
* For the [invoice calculation](scripts/Uniform2754WorkerThreeLateInvoices.py),
  eligibility and the base invoice are unchanged. In a kept invoice
  the same band argument applies. In a detailed price the number
  of hot entries in each strip can only increase. Changing v from
  1 to 4 increases or preserves each of the four components of
  [a detailed tick](scripts/Uniform2754WorkerThreeLateTicks.py) at each
  degree. Folding nonnegative ticks against the nonnegative level
  charges preserves order. The fallback price uses the same total.
  Taking the minimum of two complete invoice sums preserves order.
* At age two, for blocks 1 through 7, the invoice is zero. With
  x and y fixed, neither branch of the successor rule reads z.
  Replacing old entries by cohort-three entries can only increase
  coefficients because h ≥ old on each grid. If z was zero the
  first new entry has the fixed hot tag 2. The product may be
  permuted to compare corresponding entries.
* Addition, division with upward rounding and grid rounding are
  monotone. Hence the reference charge at s is bounded by that at
  L(s), even if some successor has no stored row.

Apply this comparison **before** looking up a stored value or
reconstructing a missing row. Compare only to the reference recurrence.
Rounded stored values need not be monotone. For each input, compare to
the reference at its lifted state, then use the stored test or apply
the one-step comparison with the already bounded successor. The
[marker test](LateDirectPages.md) still has to account for every
positive missing term. An invalid preimage must never produce an
accepted lookup by truncating a count. For a packed implementation
test validity, lift, decode and compare the complete lifted state.

## Sharing the incoming bit

At fixed load, block and lifted window, the successor vector is
independent of the incoming bit. A candidate second saving is to
replace each pair of rate entries by r₀ + 2^8192 r₁ for the continuation
only. The raw charge is linear in those entries, including the pooled
suffix. Separate the two components before division, adding invoices
or rounding. Check both stored inequalities independently.

For the size of the low component, cap every numerical successor at
2^4096, with a missing-entry marker at most this large. Capping a
covered upper value preserves coverage because the cap is at least
the marker. A 21-bit rate decodes below 2^1035. Each rate contraction
has at most 4·29 terms. At n ≤ 28, the sum of unscaled triangle
coefficients is below 2^(13·28) for the shared blocks and block one.
Indeed each linear factor evaluated at (1,1) is at most 7681.
The same bound applies to the pooled product at one. D ≤ 2^21 and
16 times the radix is below 2^15. Even including both branches the
low raw charge is below

    2^(1+4096+1035+7+13·28+21·28+15·28) < 2^8192.

Use together only rows with matching count and tag keys. If just one
bit is requested, no certificate for the other bit is implied.
