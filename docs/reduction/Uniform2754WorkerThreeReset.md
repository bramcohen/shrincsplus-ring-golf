# Counting after a disclosed alternate site

**Paper result, unrefereed.** A positive witness for an
earlier Immediate can change the next site bound. The
distance-1023 parent can reach a specified distant site
with probability 1/512 nine steps later. The following
bounds allow for that observation and for the final
prescribed turns of [Release](Uniform2754WorkerThreeRelease.md).

## 1. Histories covered here

Use the path and log conventions of [History §§1–2](Uniform2754WorkerThreeHistory.md)
at a fixed target path and fixed ranks. A log records
center status through date t and resolution on days before
t. One can also grant resolution from the off-center
sibling parent on both turns. Specify in advance where
that convention is used. It preserves the paired first
turn in the counting argument.

Allow positive disclosures of a designated owner's site
as the cold or hot alternate C or H of
[Free block §3](Uniform2754WorkerThreeFreeBlock.md).
A disclosure fixes a site. It makes no exclusion about
whether any other owner could supply that same site.
Assume earlier observations end at the indicated prefix,
with no additional restriction on its free bits except
the subsequent log. In particular one may sum over all
choices of witnesses for an upper bound. Testing the
failure of other candidate witnesses before this choice
requires a separate argument.

Consider a helper off center at t. Split by the last
disclosure or observation of a resolution or a center,
and by the earlier prefix. Use the rows below. The age h
counts the free bits from the specified origin through
the site at t. The parameter e is the first age at which
a new distant site is possible.

| Origin | h | e |
|---|---:|---:|
| Unobserved start of width 2^B | B+t | 11 |
| After a forced departure or a forced sibling visit on s | t−s−1 | 10 |
| At a resolving off-center sibling parent on s with both turns allowed | t−s | 10 |
| At the disclosed C on date s | t−s | 9 |
| After an exposed turn leaving distance two on s | t−s−1 | 9 |

The exposed-turn row concerns a fixed outcome, for example
a send from H on a repeat. On a change, H either enters
the center or misses it at distance one. An entry leads
to a later center observation. A miss starts the ordinary
distance-one row. A repeat with a hidden turn gives the
paired row. When H itself is specified at t, keep it
separate. It is already at one of the two relevant
parents. A C specified at t cannot hit or enter there.

For the first three rows the distance argument is in
History. From C, whose displacement is ±1023, either
next child has absolute displacement at most four after
reduction. At ages 1≤i≤8 the distance is at most
5·2^(i−1)−1≤639. From a fixed displacement of size two
the distance at age 0≤i≤8 is at most 3·2^i−1≤767. These
are below the distance 1023 needed for any alternate.

## 2. Bound a specified site

Set B=0 off the root. Put H(i)=⌈2^i/2049⌉ and

    U(h) = 2^h − [B>0] 2^(h−B)
           − Σ_{i=e}^{h−1} 2 H(i) 2^(h−i).

At date t+d, 0≤d≤4, test a specified off-center parent
of either target child. For d>0 one can instead test an
alternate needed by Immediate on the preceding day.
Stop at date 46. With ordinary free turns the probability
on the selected history is at most

    p(h,d) = [h+d≥e] H(h+d) / (2^d U(h)).

For the denominator, discard the center start at the root
and both possible off-center parents at each relevant
intermediate date. The remaining strings give the required
silence and stay off center. In particular the first bit
of a paired observation is still counted on both branches.
For the numerator discard the intervening log restrictions.
The available bits generate an interval of consecutive
integers, so a specified residue has at most H(h+d)
representatives. The initial paired or cold site is
fixed before this count begins.

The [integer check](scripts/Uniform2754WorkerThreeReset.py)
gives the bounds below in units of 1/1024.

| Row | h+d<9 | h+d=9 | h+d=10 | h+d≥11 |
|---|---:|---:|---:|---:|
| e=9 | 0 | 2 | 256/255 | 17/32 |
| e=10 or 11 | 0 | 0 | ≤1 | ≤1 |

If the next turn at the specified off-center parent
is still fair, the joint event of reaching that parent
and entering before the cut has probability at most
(1/512) · (1/2) = 1/1024. The site test alone can
cost 1/512 at age nine.

## 3. Include the last prescribed turns

If the last k of the d turns have at most one completion
per prefix, 0≤k≤min(2,d), replace p(h,d) by 2^k p(h,d).
Indeed the denominator has only d−k extra free bits.
Each acceptable prefix still maps to a different full
bit string in the old numerator. This is a bound on the
integral after the pin factor is taken outside as in
Release §1, before conditioning on successful completion.

For example, consider the cold partner at date a+u of an
entrant at local day u≥1, with a the block start and
a+u−1<j. For a partner with first pin T, the
[quiet lemma](../../src/Uniform2754ChainRepairPhysicalQuiet.lean#L32-L56)
rules it out if T−(a+u−1)≤9. Otherwise r=T−11≥a+u−2.
At most two bits up to the partner site are prescribed.
If r≥a, §2 starting at a and the factor above give 1/128.
An owner without a pin has the smaller bound 1/512.

There is one cut before the block to check. If r=a−1 then
u=1. Use the history through r, followed by two prescribed
turns. A helper on center or at the sibling parent on r
is too close two steps later to supply C. On the other
histories one may exclude that off-center parent at r,
replacing U(h) by

    U(h) − [h≥e] H(h).

The check still gives 1/128. This covers recording that
the granted direct hit failed on r. As in Release §2 a
center at r+1 cannot reach the pin. The argument requires
that the remaining history does not further select the
site at r. In particular it cannot be applied after
revealing the completed path to the pin.

## 4. Why the ninth step matters

Take width 16 and three lifted sites at date seven
equal to 1, 1024 and 1025. These can start at 0, 8 and
8 respectively. The target's last bit is one. The two
helpers supply C and H on day six, with no Direct from
either. The first helper is at displacement 1023.
Let the next nine target turns encode 256, then take
target turn zero. After nine turns the first helper's
relative site is

    1023 · 512 + w − 256 ≡ 1025 + w (mod 2049),

where w is uniform from 0 to 511. The off-center sibling
parent is 1025. Only w=0 gives that site. No previous
step of these nine tests the corresponding free bits via
a center or direct hit. This example concerns one exposed
site and its log. It does not impose all the tests of an
entire schedule.

From `docs/reduction`, run

```sh
python3 -IB scripts/Uniform2754WorkerThreeReset.py
```

The check uses the History script and Python 3.11 or later.
It checks 1,125 free rows, 2,675 choices of the final
prescribed turns, 225 previous-cut bounds and the example.
It does not give a four-day comparison for a population
of such rows or remove pending Joined tests.
