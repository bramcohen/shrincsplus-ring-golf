# One series for all retained counts in the 2752 rank calculation

## Approach and estimate

When evaluating the ordinary rank and the terminal selection in
Python, fix the book, early and late counts e and l, and due mask m.
Sum the offers with equal projection mask and survivor polynomial
before raising that polynomial to powers k. At book 4 the two
calculations can use the same signed sums. The narrow book-4 case
has 2338 profile entries and 860 different survivor polynomials.
Computing all retained counts at once replaces repeated multiplication
of large powers by a sequence of shifts and small products. The
possible gain is largest for many k at e+l ≤ 5. On wide rows only
one profile is used and the ordinary direct formula is retained.

## Proof

Use X=2^576 and write the survivor polynomial as C=x+yX. The
multipliers of C^k are independent of k. For projection M, version
v and fixed due mask m, let B(M,C,v) be the sum over matching
profiles of their frequencies times the offer factor

    lo^(e−el) hi^(l−ll) product_{j in m} prices[j].

Here el and ll are twice the numbers of due bits in the first and
second pair respectively. Omit masks with negative residual exponents.
The product of falling factorials and 2^(4−popcount(m)) is common
to every projection and both versions. Starting at B, iterating
W ↦ xW + (yW << 576) yields exactly B C^k by induction. Sum the
iterates at equal k before applying the common multiplier.

At each of the four bits, subtract the bucket with that bit set
from the one with it absent. After any initial segment of bits the
bucket at d is the signed sum over supersets obtained by adding only
processed bits, by splitting on the last bit added. Thus the complete
transform is the signed sum in SixRank.group. Its values at
d=(m>>1)+8h feed the ordinary output with input bit m mod 2 and
output bit h. Denoting the two versions after scaling by p and t,
the contribution at m=0 is (8t,4(p−t),0,0), and otherwise is
(0,0,p−t,2t). At book 4 every output word also has the terminal
value p+t, multiplied by four only for m=0. This is exactly the
mask_rows value. Use integer sums before reading the limbs, with the
existing 560-bit coefficient bound. No change is made to the price
ceilings, filter for fresh states or tag erasure.

## Comparisons

For each narrow triple use four ordinary books 1 through 4, both
input flags and both freshness choices. Compare the resulting
16 lists of transitions to terms. Also compare the three terminal
selections to selected. At load six all 77 triples with e+l ≤ 5 and
k+e+l ≤ 6 agreed (1463 checks). The new series took 1.09 seconds
and the direct routine 5.48 seconds. On the boundary k+e+l=28
all 21 narrow triples agreed (399 checks). Including construction
of the series for the smaller k, this took 8.77 seconds against
13.47 seconds for the direct boundary calculation alone.

Run scripts/RetainRankSeries2752.py to repeat both comparisons.
With the series enabled in RetainPartition2752.py the three complete
load-ten numerators remained identical. Elapsed time was 69.92
seconds and peak resident memory was 369,180,672 bytes, compared
with 86.27 seconds and 370,540,544 bytes before the change.
