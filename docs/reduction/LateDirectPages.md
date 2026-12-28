# Breaking the late calculation into checked pages

## Approach

Use the two [checked rate banks](LateDirectRateCache.md) and stop the
backward calculation at every block boundary. Store a rounded upper
charge only where a positive path from an opening needs it. Each check
of a block reads a fixed successor page. This lets the kernel release
temporary values between batches of rows. A synthetic unbroken
calculation at load seven reached the worker memory cutoff. That
experiment used artificial terminal charges, so gives no estimate of
the full fee.

## Missing entries

Use the sparse completion theorem from
[LateDirectSparse](../../src/LateDirectSparse.lean). For any natural C
put C at each missing successor in a numeric evaluation. Define

    x ≼ y    iff    x ≤ y or C ≤ y.

This relation is preserved by addition and multiplication by a common
natural. For zero weight both products vanish. For a positive weight
the new right side is at least the old one. For every completion
matching the stored entries, the actual successor is related
pointwise to the numeric successor.

Propagate the relation through each nonnegative sum before upward
division. The detailed part uses the selected tag pair or the exact
fallback. The pooled calculation uses the actual suffix with no
subtraction. At block zero the detailed cutoff is n+1, so this suffix
vanishes. No pooled rows are stored at block zero. At block ten neither
continuation is used. At all other rows check that the computed raw
continuation is strictly below C. Then the relation implies an ordinary
inequality and monotonicity of both ceilings gives a valid bound for
every matching completion. Any positive contribution from a missing
entry would force the raw sum to be at least C and fail the test.
This permits the fast integer product with no optional values in its
inner loop.

## Price and size estimate

For the rounded rate replay, first carry out both upward divisions
at each row. In units of the grid L add one and round the result up
to 12 significant bits, exactly as in the rate bank. Store the
resulting code using 19 bits. The largest decoded grid multiplier in
the replay had bit length 230. Each block now reads the newly rounded
successor values.

There are 1,413,618 stored values. The minimum margin fell from
7,031 ppm to 5,344 ppm at width 64 and load 20. Across the 66 cells
the high charge rose to 654,649,862 ticks. Including 16,334,585 low
direct, 89,609,654 projected and 384,789,314 incomplete gives
1,145,383,415 ticks, leaving 54,187,529. This is an estimate using the
rounded terminal charges. The definitive comparisons must use the
actual invoices or a proved upper bound. The value payload alone uses
6,714,686 hexadecimal digits, before addresses and Lean framing.

## Page lookup

At each load share the index among blocks with the same set of
occupied fine rows. Use a 26-bit key for a fine row. Starting from
the low end, use one bit for the flag, two for age, five each for
k, x, y and z, and one each for the three tags divided
by two. Hash the key twice modulo 2,147,483,647. The first hash
selects a displacement from a table with one bucket per three keys.
The second, plus that displacement, selects a candidate row. Process
large buckets first when searching for displacements. A bucket with a
single key can use any available row.

The hash parameters are untrusted. Check the index limit and compare
the entire decoded row with the requested state. This works even for
arguments outside the key format. A bad address can cause a miss, but
never returns the price of a different state. Therefore checking the
row bound at each index suffices, regardless of whether all indices
are used. Pool rows use the direct position 2k plus the flag and zero
for absence. Splitting the index range into consecutive batches
preserves the same universal statement.

Run `python3 -I -B docs/reduction/scripts/late_direct_pages.py` from
the repository root. Each of the 22 loads used five distinct maps.
Packing and checking every address, the value streams, direct pool
slots and shared directories use 9,353,378 hexadecimal digits before
Lean framing. The indexed replay recovers the same 5,344 ppm margin.
