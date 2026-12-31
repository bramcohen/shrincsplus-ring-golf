# Five printable digits per 32 bits of an existing cost input

The 90 large inputs to ShrinkCostDiff2752.read in S are
already used under eval%. Change only how each packed natural
is written. Keep the predictor, length, array of prices, all
level checks and the final root inequalities unchanged.

## Exact conversion

Split the integer into little-endian 32-bit words. For each
word output five base-85 digits, least significant first,
including the high padding digits. This suffices because
85^5 = 4437053125 > 4294967296. For digit d write ASCII code
35+d except that digit 57 is written as 33. This omits both
the double quote and backslash and never uses whitespace.
Use an ordinary Lean string. Convert code 33 back to 57 and
subtract 35 from all other generated codes. These two maps
are inverse on digits 0 through 84 since 33 is below 35.

Let word j be wⱼ. For each group, start with zero and fold
its five decoded digits in reverse, updating x to 85*x+d.
After k steps the result is the quotient of wⱼ by
85^(5−k), by successive Euclidean division. In particular
step five gives wⱼ. Now fold the words from last to first
by x ↦ (x << 32) + wⱼ. Before processing word j the accumulator
is the original input divided down by 2^(32*(j+1)). The same
division identity gives the target integer at termination.

For a bounded-depth variant, interpret a group of words as
a pair (z,n) of value and bit count. Join adjacent groups
in source order by

    (x,a) ⋄ (y,b) = (x + (y << a), a+b).

Associativity follows from distributivity and the shift
composition law. Use the identity (0,0) to pad a final odd
group. Repeated pairing has depth at most 11 here since
the longest input has 1626 words. This also avoids repeatedly
copying the full high prefix. The decoder can reject noncanonical
codes, partial groups and words ≥ 2^32. Place it in the existing
helper module and apply it inside the existing eval% expression.
Keep all proofs checked on the resulting literal lists.

## Pilot

Use src at 315d20a4c for Alias29Diff0…7 and Uniform2754V4…6,
in lexicographic module order. Match the following in file order.

    ShrinkCostDiff2752\.read [0-9 ]+0x([0-9a-fA-F]{100,})

I encoded and decoded every captured integer, checking equality.
All 90 passed. The sum of hexadecimal lengths was 509500,
the new string payload 318650 B, maximum 8130 B. The SHA256
of the ASCII payloads each followed by LF is
1c4c1f7a0925ebce5bd6d997316d77e3f24bcb91026791e3a834603e71b061a2.
The two quote bytes replace the old two prefix bytes. This
digest supports reproduction only. The kernel continues to
check the actual input values via the original decisions.

W19.14 in ReaderTradeCensus2752 budgets 10850 B of the 190850 B
gross for decoding, calls and packaging. Allow 20 CPU seconds
for decoding 63730 words across the 90 elaborations, roughly
0.31 ms per word including parser effects. This is a planning
allowance without a timing sample. Reverting to hexadecimal
buys back any extra time. Check with the actual selected files
before counting it. Drop credit on any replaced price literals.
No credit here for Outside, image or Product data. In particular
do not multiply this rate by the size of tables already removed.
