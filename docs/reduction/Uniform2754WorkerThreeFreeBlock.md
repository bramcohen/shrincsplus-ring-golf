# Three and four ordinary days with free helpers

**Paper result, unrefereed.** The comparison in
[Two days §1](Uniform2754WorkerThreeTwoDays.md) extends to
three fully active days with arbitrary ranks, and to four
fully active days with a fresh middle word. In the latter
case we average each helper's two relevant rank comparisons
jointly. No independence of digits within a word is needed.

## 1. Which histories and which continuation?

Fix the target path. Take q≤29 independent free helpers,
each conditioned on a positive whole [log](Uniform2754WorkerThreeHistory.md)
through date t. There is no site pin, outstanding test or
forbidden day. Use L consecutive days starting at t, with
width · 2^t > 1024 throughout this result. Take either

* L=3, t≤43 and all ranks fixed, or
* L=4, t=4b with 2≤b<8, the target word fixed and each
  helper's current word independently uniform on the 1,445
  [middle words](../../src/Alias29Paths.lean#L12-L14).

For four days one can fix previous ranks. Conditioning on
the logs through 4b still allows replacement of the current
word, as in [weight_word](../../src/Uniform2754HighSourceOrderedEventOrdDrawUniform.lean#L17-L34).
Current words must be independent of starts and turns.

Take any required subset J of the L days. Let N count
helpers on center at t+L. Put a=1/1024, c=q(q−1)a²/4,
w=c/4. Use the independent [abstract transitions](../../src/Uniform2754HighSourceOrderedEventOrdBellmanTable.lean#L14-L34)
starting from the same center statuses and ranks. Off center
the three outcomes are a hit remaining off with probability
a, an entry without a hit with probability a/2, and silence
otherwise. On center one leaves and hits with probability
1/2, otherwise stays and hits exactly on a passing rank.
Let M be the abstract exit count and Z_d be one if any
abstract helper hits day d, and c otherwise.

For every nonnegative nondecreasing function v,

    E[1{each d in J has Direct or Immediate} v(N)]
      ≤ E[(∏_{d in J} Z_d + w Σ_{d in J} ∏_{i in J except d} Z_i) v(M)].

One may raise v(M) to v(M+2) on every warm summand and
round either fee upward. Clipping and any fixed extra count
may be included in v. This is a local statement about the
abstract transition. The intermediate comparison using
the [same physical history](Uniform2754WorkerThreeSameCell.md)
on the right can fail.

## 2. Three or four profiles per owner

Take an off-center owner. Split its log at the last
observation as in [History §2](Uniform2754WorkerThreeHistory.md).
Use h=t+B and e=11 at a root of width 2^B. Otherwise put
B=0, e=10 and use h=t−s−1 after a forced turn at s or
h=t−s for the paired visit and send at s. Keep the paired
turn free. Put H(i)=⌈2^i/2049⌉. With the root subtraction
included only when B>0, write

    U = 2^h − [B>0] 2^(h−B) − Σ_{i=e}^{h−1} 2 H(i) 2^(h−i).

At each local date d=0,…,L a specified alternate site
has probability at most a r_d where

    r_d = [h+d≥e] 1024 H(h+d) / (U 2^d).

Indeed the denominator counts from the original history
and allows all d subsequent bits. The numerator only tests
the site. For the alternates required at d by Immediate on
d−1 measure the last distance from the sibling, a child
of the preceding center. The same bound on displacement
before reduction applies since either child is at most
twice the preceding distance plus one away. This gives
the stated impossibility before e for those sites too.

Write r=5/9. Use the following upper profiles for the vector
of rates in units of a.

| Length | Profiles in chronological order | Mixing probabilities |
|---|---|---|
| 3 | (1,r,r,r), (0,1,r,r), (0,0,1,r), (0,0,0,1) | r, r(1−r), r(1−r)², (1−r)³ |
| 4 | (1,r,r,1,r), (0,1,r,r,1), (0,0,1,r,r) | r, r(1−r), (1−r)² |

The [driver](scripts/Uniform2754WorkerThreeFreeBlock.py)
checks U>0 for all B≤h≤46+B−L. When every r_d≤r, the
mixture dominates coordinatewise. Otherwise one listed
profile dominates all coordinates. For example, at length
four the first profile covers a peak on date zero or three.
Sample the mixture once for the whole owner. The next
construction is linear in all its entries.

## 3. A row for the first distant site

Use local dates. D_i supplies a direct hit, C_i and H_i
the two alternates at date i+1, respectively at distances
1023 and 1024 from the center. By [History §4](Uniform2754WorkerThreeHistory.md)
it suffices that each required day i has D_i somewhere
or both C_i and H_i somewhere. Combine owners by union
of bits and addition of exit counts.

For a profile p use units of 1/73728 and x=72 p_d at date d.
The following list assigns mass for all dates in a single
row. Unused mass is silent and exits off center.

* If d>0 give mass x to C_{d−1} alone.
* If d=L give a separate mass x to H_{d−1} alone and finish.
* If d<L give mass x to D_d. Include H_{d−1} on this outcome
  if d>0 and the target turn repeats.
* If d<L give mass x/2 to entry at d, then use the true
  centered transitions from d+1 up to the first departure
  or exit. Include H_{d−1} on the entry if d>0 and the turn
  changes. In that case also give a separate mass x/2 to
  H_{d−1} alone for a missed entry.

To see the coverage, translate the center at date d to
zero. For missing turn m the two off-center parents of
the target children have offsets 1024+m and 1024+(1−m).
The first can supply D_d and the second can enter on
one fair turn. At d>0 the two alternates for the preceding
sibling have offsets 1024+2m′−1 and 1024+2m′, where m′
is the preceding missing turn. Thus C is separate and H
coincides with the first parent on a repeat, the second
on a change. The incoming site is tested before the turn.

From any of these distant sites the next displacement has
absolute value at most four. The next three bounds are
9, 19, 39. There is no new distant site in the interval.
An off-center near descendant cannot reach the center
without such a site, since the only other parent of that
child is the center itself. This also applies after a
centered departure. Thus the relevant categories are
disjoint except for the shared H bits already included.
A trajectory needing no bits and ending off can be
assigned to silence. Granting an unconditional D at the
sibling parent only increases the event. Increasing any
listed category to its bound takes mass from silence.
The entire list fits even if every rate is one.

## 4. Fewer rank patterns by sharing entries

For an initially centered owner use common turns until
departure. Its physical path cannot contribute again after
departure. Ignore any later abstract gains. For an off-center
owner with first profile, the upper row enters at d=0
with the same probability a/2 as the abstract row. Couple
that event, and likewise use common centered turns until
exit or departure. Condition on which owners take these
shared paths and on their contributions. Remove all such
owners, delete the days already supplied from J and shift
v by their common exit contribution. On the right discard
the warm terms for deleted days. Lower both fees to those
for the remaining n owners.

The remaining rows are independent. The first profile has
total mass 1−a/2 on both sides before renormalizing. For
all other profiles keep the abstract entry on date zero
but ignore its possible rank hit on day one. This can only
lower payment. Physical entries on those profiles start
no earlier than day one. Thus only days two and later need
rank comparisons. For three days split the first two
profiles by the last rank bit. The other two cannot have
a physical stay on day two, so lower the abstract rank
bit there to zero. This leaves six types.

For four days use the joint distribution of the last two
rank comparisons for each of the three profiles. The
removed event was independent of this owner's word.
The driver reads [the alphabet](../../src/Alias29Alphabet.lean)
and counts the four outcomes against each of the 71 possible
last-digit pairs of the target. For every fixed pair,
different remaining owners have independent words.

## 5. Integer verification

The [checker](scripts/Uniform2754WorkerThreeFreeBlock.cpp)
uses a variable X counting owners off center at exit.
For each set of bits to avoid, one owner contributes the
linear polynomial (allowed centered mass) + X (allowed
off mass). Multiply over the remaining owners. On the
physical side each required day replaces unrestricted mass
by the following inclusion and exclusion, independently
as a linear operation on the array of avoidance counts.

    all − avoid(D,H) − avoid(D,C) + avoid(D,H,C)

On the abstract side Z_i=1+(c−1)1{no hit at i}. The
coefficient of avoiding the days S⊆J is therefore

    (c−1)^|S| (1+(|J|−|S|)w).

Here c and w use n. Prefix sums of coefficients through
degree j test the exit threshold n−j. Every admissible v
is a nonnegative linear combination of these thresholds.

For clarity, let T=2048^L. Multiply masses in 73728ths by
T/8192 and abstract masses in Tths by 9. Include the helper
word multiplicities for length four. The two sides then have
identical total mass before applying payments, even after
the shared entry is removed. Each factor is at most
9 · 1445 · T and fits in an unsigned 64-bit word. Scale
the payments by 2^(24L) to clear fee denominators.

The checker evaluates polynomials as integers at X=2^W,
where W is Q(11L+14)+24L+2 rounded up to a multiple of
64. Each threshold total on either side is strictly below
2^(W−1), since 9 · 1445 < 2^14 and 1+4w<2. All operations
before extracting signs are exact integer operations.
To sum prefixes multiply the difference by (1+X),
(1+X²), (1+X⁴), … through powers ≤n modulo X^(n+1).
Add 2^(W−1) in every field. The bound just proved puts
each biased coefficient in [0,2^W), so the high bits
test all signs without interference between fields.

| Days | Turn patterns | Histograms per pattern | Threshold tests per pattern |
|---|---:|---:|---:|
| 3 | 4 | 1,344,904 | 268,980,800 |
| 4 | 8 | 71 · 4,495 | 112,339,040 |

The table uses Q=28 and enumerates all nonnegative type
counts with sum at most 28, including zero. The separate
run with Q=29 checks the additional histograms of sum
exactly 29. If any shared path is removed in §4, the
remaining count is already in the first table.

| Days | Turn patterns | Extra histograms per pattern | Extra threshold tests per pattern |
|---|---:|---:|---:|
| 3 | 4 | 278,256 | 66,781,440 |
| 4 | 8 | 71 · 465 | 15,847,200 |

Every test is nonnegative.
Undo the conditioning of §4 and the profile mixture of
§2 to obtain the comparison.

## 6. Reproduction and limits

From `docs/reduction`, use Python 3.11 or later, C++20 with
64-bit unsigned long, GMP with C++ support, and pkg-config.

```sh
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 3 --jobs 3
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 4 --jobs 3
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 3 --extra-owner --jobs 2
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 4 --extra-owner --jobs 3
```

Each line gives the length, a mask of adjacent turn changes,
the histogram count and the comparison count. Order may vary.
Use `--changes 0` for the all-repeat case alone.

The [ordinary bucket](../../src/Uniform2754ChainThreeLedger.lean#L17-L33)
has at most 28 helpers. The extra run allows a 29th free
helper under §1. The [padded suffix](../../src/Uniform2754ChainThreeBook.lean#L59-L73)
adds a launched carrier whose law still has to be justified.

The statement excludes the block in which ordinary rates
first turn on. A final Immediate witness may reveal a site
at the next boundary. Applying the result again would
require proving the next conditional bound on that finer
history. Pinned owners, deeper Joined tests and the total
numerical ledger also remain separate obligations.
