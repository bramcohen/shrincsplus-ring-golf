# Exact seventh-stage peak at zero late entrants

Use SourceLanePeaks2752 at 16e20263b and the catalogue
identification in SourceReview2752. Put c=k+n≤28, n≤25 and
j≤c. The target, specialized to the installed paired book, is

    FoldFees.frontPeak shelf 16 m k n j =
      FoldFees.aTick shelf 16 7 m k n 0 j false +
      FoldFees.aTick shelf 16 7 m k n 0 j true

for each mask m. The result holds at the native shift 500
as well as when each summand separately uses shift 32+8n.
The mask used for the front charge is nonempty.

## Argument

Fix a target word of book two, with the four variables x of
[DirectOpenRanks](DirectOpenRanks2752.md). For a monomial of
support A, its contribution after inversion at mask m is

    ∑_{m ⊆ S ⊆ Aᶜ} (−1)^(|S|−|m|) = [m = Aᶜ].

Indeed the interval is empty unless m⊆Aᶜ. When the inclusion is
strict, toggling any fixed position of Aᶜ outside m is a
sign-reversing involution. In the equality case there is one
positive term. Hence the projection at **each** m preserves
coefficient inequalities between polynomials. This is stronger
than a bound on the sum over masks.

Apply this functional to the two successive differences
P(t)−P(t+1), Q(t)−Q(t+1) of DirectOpenRanks. Their coefficients
in x and J are nonnegative for t<n. Read digit j and sum with
nonnegative multiplicities. By Listed.exact in
[ChainRimBook](../../src/Uniform2754ChainRimBook.lean) the short
evaluation at t=0 and full evaluation at t>0 read precisely
these signed counts for the installed histograms. The common
denominator at phase zero is 1445 (16·1445)^c 4096^n, independent
of t. The phase difference has twice that denominator.
Taking positive parts and upward division preserves both orders.
The true lane at j=c vanishes for every t. Thus the sum of the
two ticks is nonincreasing on 0..n. Induction on the upper index
in peakNat gives the displayed equality. This argument makes no
claim about the eighth-stage finalCost or about arbitrary shelves.

## Compression

For the seventh book at t=0 there are 429 pairs (c,n), down
from 4329 triples. One can discard the late linear form and
combine histogram entries sharing (center, early) before powers.
For the earlier paired prefix use the two-cutoff rule of
DirectOpenRanks with h=T=0 and C=7. This still uses all t
below c=7 and only the open t=0 row above. It uses 485 rows
including 84 original triples below seven. The seventh book
uses the t=0 **masked** subset of these original triples and
also requires masked t=0 at c≥7. Thus there are only 485
distinct masked triples for both computations together,
plus 401 elementary open rows. In the prefix projection the
number of products per flag and transition is

    ∑_{q=3}^{28} ∑_{c+x≤q} (1+[x>0])
      ∑_{n=0}^{min(c,25)} (1+n[c<7]) = 100404.

The count includes zero panels and excludes grouped fees and
the distinguished initial book. The seventh-stage identity
costs zero μG. For comparison the additional prefix change at
load 22 costs 0.001174 μG after ceiling. The following cases
use h=T=0 throughout.

| C | millionths of a μG | excess over 87257178 |
|---:|---:|---:|
| 6 | 87317573 | 60395 |
| 7 | 87258352 | 1174 |
| 5 | 89638497 | 2381319 |

    python3 -I -B docs/reduction/scripts/DirectOpenRanks2752.py --load 22 0,0,6 0,0,7 0,0,5
    python3 -I -B docs/reduction/scripts/DirectZeroLate2752.py

SHA-256 of the first command's four lines with LF is
`92f1bbbb5bdf78f2bcea68d77581748667cbbcb49e00719c1f032db7e5793292`.
The second compares all 8385 survivor rows including the 15
nonempty masks with the original maximum over t. SHA-256 over
the integer rows as serialized by the driver is
`3f6b18c1e2ddf4e2737c3b6ca8a777a42ad96d2b411c1defb85328dfbe82e862`.
Both experiments reused the common book inputs. These are
integer replays and a paper reduction. The full check time
and the cost of changing the prefix across loads remain open.
