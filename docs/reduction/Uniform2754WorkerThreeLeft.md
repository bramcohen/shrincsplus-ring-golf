# The left pin on the last day of a block

**Paper result for [item 5, gap 5](CandidateObligations.md).** At a
complete list of length 3 through 10, the left endpoint has a fresh
suffix of turns even on the refined histories of
[Pending §§3–4](Uniform2754WorkerThreePending.md). The last turn can
resolve the current day **and** clear an older child. We give their
joint law, then a sufficient condition for the synthetic outcome in
the price. Bounding the conditional futures in that condition remains
part of item 4.

## 1. History and geometry

Use the pinned product of Pending, with 1 ≤ j ≤ 27. Day t = j+10
ends a block when j ≡ 1 (mod 4). In the proof below t can also lie
inside a block. At such a cut truncate the transcript by day, without
assuming that the rest of a partially read rank word is independent.
Use the exact transcript, subtracting every supplied child. In
particular, exclude the optional convention of deferring even a
visited child.

Let M be the list length minus two. By
[levels and distinct](../../src/Alias29CoverComplete.lean), every
age i satisfies i ≤ M ≤ 8 and all owners in the list are distinct.
The [trail](../../src/Alias29CoverTrail.lean) starts at 0 and ends at
2048. The [endpoints](../../src/Alias29CoverBits.lean) force x=0 on
the first tile and x=2^i on the last, each uniquely. The first must
start at 0 and subsequent left ends must be positive. The right ends
increase strictly.

Use [firstFrame](../../src/Alias29ContactsDeepSplit.lean) and
[the orientation of Pins §3](Uniform2754WorkerThreePins.md).
Position m means date j+1+m. Translate the sibling at m=0 to 0
and orient the target to 1. The turns in this frame are complemented
if the original target turn at j was zero. Keep the actual digits for
rank tests. The ring has N=2049 sites, the children of v are 2v and
2v+1 modulo N, and a pin (i,x) fixes the site 1024+x at m=i.

Write B_m for the integers in [2^m,2^(m+1)) reduced modulo N.
Through m=11 these representatives are unique. The target lies
in B_m. For m ≥ 1 through 11 a site represented by y in B_m has
two parents, reduced modulo N,

    floor(y/2)       and       1024 + ceil(y/2).

The first is in B_(m−1) and the second is outside it. Indeed for
v in [2^(m−1),2^m] the second kind supplies the pair 2v−1, 2v
where it meets the interval. Thus children within the band of
different parents in the preceding band are disjoint.

With Q and W as in Pending, Q at m=0 is empty. Inductively Q at
m ≤ 11 is in B_m, excludes the target and is disjoint from all
helper visits at that date. Old sites propagate by both children
minus W. Their children miss the two children of the target by the
preceding disjointness. A new root is the sibling and is added only
in the absence of a resolve, hence of a visit there.

Consequently any helper already in B_m cannot supply an old child
at the next step through position 11. If it is off center it cannot
resolve or enter on those steps either. If it is on center it can
continue to send to the sibling while following, or visit on
diverging. These conclusions stop before B_12, where the band no
longer has unique representatives.

### Which marked owners can be seen?

At positions 1 ≤ m ≤ i neither child given by the helper's parent
can touch B_m. Otherwise its actual position is in B_m or one step
away. Even on including those two neighboring sites there is no wrap
in the following estimate. The resulting position at i would be in

    [2^i − 2^(i−m), 2^(i+1) + 2^(i−m)),

contained in [0,640), impossible. A center at m=0 also forces a
position in B_i, impossible at the pin.

At m=i+δ with δ>0 the possible positions, including either last
turn, are the residues of the integers in

    [2^δ x − 2^(δ−1), 2^δ x + 2^(δ−1)).

For m ≤ 10 an interior tile misses the band. The right endpoint
can reach 2^m at m=i+1. If its actual child is below the band at
that step, the descendants stay below it through 10. If it enters
the band, the preceding paragraph about helpers in the band
applies. For the left endpoint the negative part wraps to sites
above the band through m=9 and the nonnegative part stays below.
Its first possible contact is at m=10.

## 2. A fresh suffix and the exact joint rule

Let i now denote the age of the **left** endpoint, T=j+1+i.
Fix the target, all other helpers and all coordinates of this owner
except its turns T,…,t inclusive. The pins are unaffected. Every
prior or forbidden Immediate query uses positions through j+1 at
latest. The right turn, made by another owner, is unaffected.
From T through day t−1 the two children miss the relevant band,
so this helper has no resolve, center entry or affirmative old-child
answer there. Induction on the transcript gives the same queries and
answers, including center flags at t, for every choice of the turns.

By [draw](../../src/Alias29ContactsDraw.lean) the turns are independent
fair bits before imposing the transcript. The preceding invariance
therefore gives a uniform integer w formed in chronological order
by those 10−i oriented turns, even after imposing the transcript
through day t−1. This also holds on any positive union of such
slices with the same target and list. It need not survive revealing
a later witness or the exact site of this helper at t.

Put d=2^(10−i), R=N−d/2. At t the two children, visit first, are

    p = (R + w) mod N,       p′ = (R + (w xor 1)) mod N,   0 ≤ w < d.

Write y in [1024,2048) for the next target and s=y xor 1 for its
sibling. The two children cannot be y,s in either order. The
unreduced pairs start at an odd number R and the target pair at
an even number. Wrapped sites lie below 1024. Thus the following
three events are disjoint, with the displayed probabilities.

| Letter | Test | Mass |
|---|---|---|
| V | p=s | 1[s≥R]/d |
| S | p′=s | 1[s≥R]/d |
| E | p=y | 1[y≥R]/d |

S is a send opportunity. Apply the original rank requirement to
obtain a good send. For a joint update, remove from the children of
Q_t all supplies of the other helpers, leaving U. Compute D_t from
those helpers' resolves, V and the good part of S. Then

    Q_(t+1) = (U ∖ {p,p′}) ∪ (if D_t then ∅ else {s}).

Here U misses y,s. Any u in U is cleared by this owner exactly when
u ≥ R and w belongs to {u−R, (u−R) xor 1}. Intersect these two-element
sets for simultaneous clearances and intersect with the specified
letter's test if needed. Two such sets coincide or are disjoint.
On any of V,S,E at most one old child can be cleared by this owner. Without a letter the
pair can clear two, necessarily from different parents in B_9.

Equivalently, on the fixed slice average the actual payoff over all
d values of w, using the indicated p as the helper's next site and
the indicated Q at the exit. This includes future effects of the
other child even when S fails the rank test. One can first pair the
two w's differing only in the last bit. They give the same old
clearances, with the visit and send interchanged.

## 3. When a single synthetic outcome suffices

Suppose t ends the block. Work at one incoming coordinate on a slice
where the three probabilities above are constant. Let X bound the
conditional mean of the nonnegative remaining payoff off V,S,E.
Let Y bound it on each of V,S and Z on E. Empty branches impose no
test. Include in these means the old-site update, the actual center
flags, the remaining tests and any weights. For S, even if a quote
prepays the day, its comparison must cover the insufficient-rank case
with whatever obligation that case leaves.

Write a=2^(M−10). The unconditional mean on the slice is at most

    X + a (2 (Y−X)₊ + (Z−X)₊),                      (1)

where r₊=max(0,r). Indeed the exact mixture of the bounds is X plus
the two actual sibling masses times Y−X and the entry mass times
Z−X. Drop the negative terms and bound each mass by a. Equivalently
use one synthetic draw with three disjoint atoms of mass a, retaining
the larger of X and the corresponding quote on each, and X elsewhere.
This is a probability law since 3a ≤ 3/4. It requires no monotonicity
of any of the three quotes.

At fixed target path and fixed list the masses do not depend on the
fresh rank words. One may average the branch integrals over those
words before (1) if the earlier conditioning leaves that distribution
intact. When these probabilities differ across slices, apply the
comparison separately or prove bounds for the corresponding weighted
integrals. Averaging the three bounds before a positive part is not
in general an upper bound on the average of (1).

In the candidate [mixed rows](Uniform2754WorkerThreeMixed.md) the
intended X is the ordinary quote including its single warm terms,
Y prepays bit 3, and Z increases the entering count by one before
clipping. In constructing Y retain the old day-3 warm term as well.
Setting the paid bit would omit it from the usual warm loop. Add
the day-3 warm fee times the base quote with bit 3 paid and shift
+2, rounding up. For integral quotes, (1) rounds up to

    X + ceil((2 max(0,Y−X) + max(0,Z−X)) / 2^(10−M)).

This identifies the arithmetic used for the last day. The three
conditional comparisons are open. Ages nine and ten and reused
heads require separate arguments.

## 4. Why the old update matters

Take width 16, four helpers, j=9, t=19 and the triple (0,0),
(1,1), (1,2). The following are start sites and 20-bit chronological
prefixes, displayed as integers.

| Path | Start | Prefix |
|---|---:|---:|
| Target and fourth helper | 0 | 1538 |
| Left | 1 | w |
| Middle | 0 | 1025 · 512 |
| Right | 0 | 1026 · 512 |

Use identical legal ranks except for the fourth helper in blocks 2
and 4. In both blocks the target has (0,1,3,8). Give that helper
(0,0,4,8) and (0,0,5,7) respectively. It is lower exactly on
days 9,17,19. Its earlier resolves suffice on the unused bucket
before 9. Day 9 has neither Direct nor Immediate. Every w from 0
through 1023 has the indicated pins and the same transcript up to
the last day, with Q_19={770,771}. The other helpers supply none
of the children 1540 through 1543.

Only w=2,3 resolve day 19. These are **exactly** the two w's that
clear 1540. So the joint probability is 2/1024, whereas multiplying
the marginals gives 1/262144. At w=4,5 the same helper clears
1541 and 1542, one from each older parent. This is a positive
prefix example. It assumes no success of the terminal tests.

Run the [check](scripts/Uniform2754WorkerThreeLeft.py) from this
directory with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreeLeft.py
```

It checks 22,539 ring parent cases, the inverse and forward sites
of all 520 short pins, 2,093,056 last-child cases, 44,000 small
mixtures and the prefix above using the actual middle alphabet.
