# The linear continuation in Product

**Paper proof, unrefereed.** For the 40 Product cells this gives
the scalar root estimate at multiplicities of nine or more and
the payment at the first discarded selection. Use the
full radii of [CandidateProduct](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidateProduct.py).
Sections 6 and 7 check the earlier definitions and the eight
replacement tables. All 1,397 missing entries are now present.

## 1. Statement on histories

Fix a target of width u=16 or 32, including all 44 directions,
and q helper labels. At entry to block j use a product of
nonempty ordinary [histories](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPairStatus.lean),
one per label. Each consists of a set of possible cores and a
positive mass bound M. Use counting measure on the set divided
by M. In particular its total mass can be below one. At the root
M is 2^44 for a label on the target root and (u−1)2^44 otherwise.
These are exactly the [root histories](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPairOwner.lean).
Take the remaining rank words and guard columns independently and
uniformly as in [decompose](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsDrawAll.lean).

Let (k,x,y,h,w) count centers, helpers blocked one and two more
blocks respectively, fresh helpers and older helpers in
[kind](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryFlow.lean). The rest are free.
Put g=111/100. The linear score is the guard fraction times the
product of the remaining [block fractions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Paths.lean)
F/N. Here N is the radix of that block and F the number of admitted
target words for the given helper words. There is no occupancy
test in this score. With T defined below its integral is at most

    g^(2x+2y+2h+w) T_j(k).                                         (1)

Here and below T and the escape radii Λ are rational values. The
integers `values` and `radius` are these quantities times 2^244.
Write up(z)=⌈2^244 z⌉/2^244.

## 2. One linear row

Partition the cores by their next four-slot
[run](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsRun.lean). The four events identify the
valid run. A centered label has an initial streak. A noncenter
stays dark, joins, visits or sends. We call the last three choices
activations. Restrict each helper set to its specified run.
For nonempty pieces [update](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryTransfer.lean)
gives the new mass M times the run price and preserves ordinary
status with mark true. Thus after normalizing by the new mass
we must multiply the integral by that price. In particular there
is no conditioning on subsequent silence. Nonempty histories have
positive mass by [totalHistory](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPairTail.lean).

The [envelope](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryEnvelope.lean) gives an
activation rate in units of 1/4096. Free labels cost at most
R=4096·`startRate u j`. Older labels cost at most two and fresh
labels at most four. The blocked labels cannot activate. A dark
run always costs one. The [initial test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsInitial.lean)
and the disjoint child pairs while u·2^t≤1024 exclude activations
before the indicated slot. The block shapes are

| Block | N | Eligible outsider slots | R |
|---|---:|---|---|
| 0 | 255 | none | 0 |
| 1 | 255 | 3 at width 16, 2 and 3 at width 32 | u/(u−1) |
| 2 | 1445 | 0–3 | u/(u−1) |
| 3 | 1445 | 0–3 | 1+1/(2(u−1)) |
| 4 | 1445 | 0–3 | 1+1/(32(u−1)) |
| 5–7 | 1445 | 0–3 | 1 |
| 8–10 | 2025 | 0–3 | 1 |

Remove the displayed rate multipliers for now and give each of
m selected noncentral labels rate 1/4096. For fixed k,m let
W_j(k,m,i) sum the products of run prices times F/N, averaged
over helper words, for runs leaving i centers. Include all
eligible runs even if their joint realization would be impossible.
This upper bound is valid because the individual terms being
added are nonnegative.

Here is a direct count of W. Fix one target word, retaining
multiplicities in the [alphabet](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Alphabet.lean).
For a subset S of the four dates, require every helper to miss
that target at every date of S. Use a single whole helper word
per block. By [frameValue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsPhysicalRun.lean)
and [offerAt](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29Synthetic.lean), on a tested date the
helper misses if its digit is strictly below the target digit.
Departure and visit give automatic coverage, hence are forbidden
on S. No signal means a miss. Define

    B_r(z) = Σ_(r≤b<4, b∉S) 2^(3+r−b) H(r,b) + z·2^r H(r,4),

where H(r,b) counts whole helper words missing the target on
S∩[r,b). This is the direction and rank numerator for a center
starting at r. It follows until departure at b or survives the
block, recorded by z. In particular B_4(z)=16Nz. The factors
for a starting center and one selected entrant are

    C(z) = B_0(z),
    E(z) = Σ_(eligible t) (B_(t+1)(z)/2 + 8N [t∉S] + 8 H(t,t+1)).

For entry at t, the streak begins at t+1. The visit and send
terms are the last two summands. These coefficients follow from
[Run.atom](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Alias29ContactsRun.lean) at boost one and
[price](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryProfile.lean). Centers have
denominator 16N. For entrants the price includes 1/4096 and
the copy counts all have a factor two, giving denominator 32768N.

Multiply the factors for labelled helpers. For any assignment
the sum of (−1)^|S| over subsets of its missed dates is one if
it covers all four dates and zero otherwise. Therefore

    W_j(k,m,i) =
      [z^i] Σ_target Σ_S (−1)^|S| C(z)^k E(z)^m
             / (N (16N)^k (32768N)^m).                            (2)

The numerator is nonnegative. Before the sum over targets
C(1)≤16N and E(1)≤96N by the four possible entry dates.
At empty S, each eligible date adds 24N to E(1). Thus the sum
of the final coefficients is at most the denominator. This works
for every k+m≤28, including k>8 and m>4.

## 3. Terminal value and backward induction

Let μ(k,t) be the mean guard fraction with k centers and t
independent uniform supported sides, with independent columns.
Use the exact means for k,t<4 and the bound one elsewhere.
By [tightLaw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryGuard.lean) and the
nonnegative replacement in [Quiet §3](Uniform2754WorkerThreeQuiet.md#3-the-corrected-guard-inequality)
with **unadjusted** masses, a fresh, older or free label costs
an independent side trial with probability 48/2048, 12/2048
or 6/2048 respectively. A blocked label cannot hit a side and
an initial pending history has the free rate. For an upper bound
raise both recent rates to 48/2048 and add the blocked labels to
the free pool. This uses monotonicity of the actual guard before
bounding any of the means.

For 0≤r≤q−k take A_r to be a sum of r trials with probability
48/2048 and q−k−r trials with probability 6/2048. Set

    T_11(k) = up(max_r E[μ(k,A_r)] / g^r),

where the quotient is inside the maximum. With r=h+w this proves
(1) at 11 since 2x+2y+2h+w≥r.

For a selection of t free or older labels and l fresh labels put
m=t+l. Write a for the number of long exits, b for short exits,
so i=k+m−a−b. By [the count equations](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2754ChainHistoryCounts.lean)
the next state is (i,y+b,a,x,h−l). The new exponent in (1) is

    2(k+m−i) + 2(x+y) + h−l.

Use the first term in the linear row and define

    Y_j(k,m,i) = W_j(k,m,i) g^(2(k+m−i)),
    Λ_j(k,m)   = up(Σ_i Y_j(k,m,i) T_(j+1)(i)).                   (3)

    C_r(m)     = [z^m] (1+4z)^r (1+Rz)^(q−k−r) / g^r,
    P_j(k,i)   = max_(0≤r≤q−k) Σ_m C_r(m) Y_j(k,m,i),
    T_j(k)     = up(Σ_i P_j(k,i) T_(j+1)(i)).

For the induction divide the remaining g factor by the incoming
one. The ratio is g^(−h−w−l)≤g^(−h−w). Allow fresh and older
labels to activate at rate four, and add blocked labels as free
choices. At r=h+w, C_r sums exactly these enlarged selection
weights including the ratio bound. The maximum **separately for
each i** dominates the choice of a common r. At block zero only
m=0 is needed since no outsider can activate. Applying the induction
hypothesis to each child and summing now proves (1).

In particular for multiplicity k₀>8, conditional on which labels
are on the root, the initial linear score is at most T_0(k₀).
This is uniform in the target. For a fixed root site s, summing
the 2^44 target directions with weight U/(u·2^44) therefore costs

    (U/u) T_0(k₀) = U · scalar0(k₀)/(u·2^244),                    (4)

where U=`Load.unitCap` at this width. This estimate also holds
after averaging over sites and sets of labels of size k₀.

To see the connection with
[ScalarRootBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellCommon.lean),
use [nuWtProd and ZProd](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPCoreQuotaV2.lean).
On a root fiber of positive multiplicity the site share is
positive, since at least one depth-four prefix is occupied.
It cancels between the probability and the score. The extra atom
`none` contributes zero. Thus the mean under this law is exactly
the uniform fiber average of the site score just bounded in (4).
The full root share argument also establishes that this is a law.

## 4. First discard

For a detailed state put n=q−k−x−y−h, including the w older
labels, and let

    Z_t = [z^t] (1+2z)^w (1+Rz)^(n−w).

Discard a selection if k+m>8, m>4 or q−n+t>9. For the **first**
such selection use

    J = ρ^n Σ_(t,l discarded) Z_t binom(h,l) 4^l
                          · g^(2(x+y)+h−l) Λ_j(k,t+l),             (5)

where ρ=40/39. Indeed, after dropping every threshold, maximize
each older rate at two and each fresh rate at four. Multiplying
(2) by the next potential and applying (1) gives (5) without
ρ^n. The leading power offsets the incoming discount. Initially
we charged (39/40)^(q−k₀), and each retained selection with m
activations earns ρ^m. If B counts the activations strictly
before this first discard then

    q−n = k+x+y+h ≤ k₀+B,      (39/40)^(q−k₀) ρ^(B+n) ≥ 1.

Each label still counted on the left started on the root or
activated earlier. Repetitions are harmless. This argument uses
actual histories before any interpolation of w. The failing
selection earns no further activation refund. Once linear, the
remaining score needs neither quota restrictions nor quiet
discounts. Both the fee and the positive part are at most the
linear amount. Branching by the first failure keeps the charges
disjoint from each other and from the wholly retained records.

Let p_j=40+12(11−j). In
[rawOffersExact](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCellCommonV2.lean)
the exact payment is 2^(p_(j+1)+80) J. In fact `selectionNum`
has common denominator given by the denominator of R raised to
n−w. The term 111^(h−l)100^l divided by 100^h supplies g^(h−l).
The remaining numerator and denominator supply ρ^n g^(2(x+y)).
The power of two in the denominator removes the 244-bit radius
scale and restores p_(j+1)+80. Division by 2^68 leaves scale
2^p_j. In `rawOffers` this payment rounds up.

## 5. Independent replay

With Python 3.11 or later and assertions enabled, from this
directory run

```sh
python3 -IB scripts/Uniform2754WorkerThreeProductLinear.py
python3 -IB scripts/Uniform2754WorkerThreeProductScalar.py
```

[ProductLinear](scripts/Uniform2754WorkerThreeProductLinear.py)
uses the whole-word counts and streak profiles in
[EarlyWords](scripts/Uniform2754WorkerThreeEarlyWords.py) to
compute (2) directly. It includes the unused second-block
shape with one earlier eligible slot for comparison with the
six-shape catalogue. It evaluates at z=2^768 and extracts
coefficients only after signed cancellation. The denominator
bound in §2 is less than 2^768, since N≤2048 and k+m≤28.
The 2,204 rows have the same digest as the independently formed
[generator rows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidateProductRows.py). The
encoding is ASCII, sorted by (shape,k,m), one line per key with
the key then all integer coefficients in increasing i, decimal
with single spaces and a final LF.

```text
84227267bb6b98f5e797cc4e96b24f8b17296cd3182a81201e7c391e1e3692c0
```

[ProductScalar](scripts/Uniform2754WorkerThreeProductScalar.py)
uses the independent counts in (2), direct binomial convolutions,
and common denominators for the two sets of rows in (3). It
recomputes all 8,616 scalar entries and 75,648 radii across the
40 cells. At block zero only degree zero is represented. In the
same encoding with keys (q,u,j,−1) for the T row in increasing
k and (q,u,j,k) for the Λ row in increasing m, the digest is

```text
1164259f50dbbe368f984390e029ea69cb8c74596a009daf9afe845418157636
```

## 6. Checking emitted data

Use a checkout with the generators and emitted cell definitions.
The check compares **every** T and Λ with the Python generator
and then checks the available Lean definitions of `scalar0` for
k≥9 and `rad` for k≤8, including default zeros.

```sh
python3 -IB scripts/Uniform2754WorkerThreeProductScalar.py --compare ../..
```

The two Python versions agreed. At `f63d6fea` all 40 generator
comparisons passed. The command then correctly rejected the
eight superseded cell definitions for q=7 through 11. The
[generator at that revision](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/generators/CandidateProductCells.py)
emitted positive radii only for m≤4 in both general emitters.
The pilot (6,16) included all required radii.

| q | Widths present | Missing positive radii per width |
|---:|---|---:|
| 6 | 16 | 0 |
| 7 | 16 | 57 |
| 8 | 16 | 96 |
| 9 | 16, 32 | 145 |
| 10 | 16, 32 | 204 |
| 11 | 16, 32 | 273 |

For example, at [q=7, u=16](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f63d6fea08648351f7dce8f50fac167b7b85da6d/src/Uniform2752FinalPProductCell7_16Defs.lean),
j=10 and state (1,0,0,0,0), the only discarded degrees are
five and six. With r_m=2^244 Λ_10(1,m) the payment in `rawOffers`
must be

    ⌈(6 r_5 + r_6) (40/39)^6 / 2^124⌉ = 28081408057009057532223.

The earlier definition pays zero. Even after the step division
by 2^68 this changes every lane by at least 95 integer units
with the same successor bank. Thus (5) requires the full radii
and banks computed with them. The digest above covers those
full values. Kernel checking of rebuilt cells is separate.

## 7. The replacement tables

The [revised emitters](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1488b6dd2e25b1bcf7931b8413bd8081b366ca12/generators/CandidateProductCells.py)
use nested matches followed by a binary lookup. For each of
the eight replacements, [ProductRadii](scripts/Uniform2754WorkerThreeProductRadii.py)
reads the three levels of `rawRad`, checks the default at
each level, and checks the address calculation, split into
subtrees and order of their leaves. For example, see the
[revised cell at (7,16)](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1488b6dd2e25b1bcf7931b8413bd8081b366ca12/src/Uniform2752FinalPProductCell7_16Defs.lean).

Here is the lookup argument with the
[common definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1488b6dd2e25b1bcf7931b8413bd8081b366ca12/src/Uniform2752FinalPProductCellCommon.lean).
At depth d, a tree built with base b and stride t returns
f(b+t·(i mod 2^d)) at i. This follows by induction, since
the low bit adds either zero or t to b and the next stride
is 2t. Four outer levels select the residue a=i mod 16.
Subtree a has depth eight, base a and stride 16. Hence it
returns leaf i for 0≤i<4096. On j≤10, k≤8 and m<32,

    i = 32·(9j+k)+m < 3168.

The guard at the leaf admits this whole range. Two Euclidean
divisions return m, k and j, in that order. The outer guard
returns zero off the box. In particular every required m
fits, since m≤q−k and all forty q are at most 27.

The command in §6 checks all 3,168 positions of each of the
eight tables against the independently computed radii, using
zero for absent degrees. All 1,397 previously missing positive
values are present. The pilot still uses a direct match. All
nine available definitions pass, including the scalar roots
for k≥9. This checks the source tables and their indexing.
It does not check the step proofs or instantiate the physical
inputs.
