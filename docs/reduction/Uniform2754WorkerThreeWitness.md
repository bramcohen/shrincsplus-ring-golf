# Summing over the owners of the two alternate sites

**Paper calculation, unrefereed.** A first successful
choice of witnesses can condition all earlier candidates
on failure. Here we pay for every ordered choice. On a
day where both a direct grant and a pair are available,
we include both options. This allows a continuation test
to name the chosen owners without excluding any others
from the same sites.

## 1. Local comparison

Use the free, fully active block of
[Carry §1](Uniform2754WorkerThreeCarry.md), with L=3 or 4
and q≤29. Keep its hypotheses on histories, turns and
words. In particular a four-day block has fresh independent
middle words for the helpers. Fix the target word. The
two-day version has the conditions in §4 below.

For an off-center helper at the other parent of the
target's sibling grant a direct hit on either turn.
For a centered helper use its actual rank rule. Call
these grants D. They cover Direct. On each required day i
the alternative is to name one owner at C_i and one at
H_i, the two distinct alternate parents at the following
date. If Immediate holds, either the sibling is occupied,
giving Direct, or both these sites are occupied.

First share the following physical paths with the book.

* Share initially centered paths up to their first
  departure or exit.
* For L=3 or 4 share helpers entering on day zero, from
  that entry up to their first departure or exit.
* For L=2 share the day-zero entrants that also stay
  on day one.

These are events on the actual histories. Delete from J
each day supplied by a shared path, giving J′. Remove the
shared owners from the tests but include their centered
exits in N. A shared path cannot supply a C or H in the
block. This follows from the distance after a departure,
and from the fact that the first entry is on day zero.

Among the remaining owners write D_i for the indicator
of some grant on day i. Let c_i and h_i count the owners
at C_i and H_i. For a nonnegative increasing exit value v
form the following payment on the physical experiment.

    Σ_{U⊆J′} (∏_{i in J′ except U} D_i) (∏_{i in U} c_i h_i)
              v(N + 1{L−1 in U}).                         (1)

The expectation of (1) is bounded by the abstract charge
from Carry with the **original J**. With the abstract
exit count M, c=q(q−1)/(4·1024²), w=c/4 and Z_i equal
to one on a hit and c otherwise, that charge is

    E[(∏_{i in J} Z_i) v(M)
       + w Σ_{d in J} (∏_{i in J except d} Z_i) v(M+2)].  (2)

The shift by one in (1) applies to a *chosen* last pair.
[Carry](Uniform2754WorkerThreeCarry.md) gives a different
comparison that counts each successful outcome once and
shifts on every occupied last pair.

### Use with a later test

Expand each c_i h_i in (1) over ordered labels. Each
term is a positive site test on the named owners. In a
block of this length one owner can occupy at most one
such alternate. It may also grant a direct hit on the
following day. One may record the whole logs of center
statuses and D grants, choosing the convention for D
before looking at the turns. On each fixed log the test
for a direct grant is determined. A term imposes no
absence of other helpers from C_i or H_i.

More precisely, suppose the remaining nonnegative payoff
on each resulting history has conditional mean at most
v(N+1{L−1 in U}). The history must retain the required
tests of the named owners. On successful samples at least
one choice in (1) is available. Multiply the payoff by
the sum of the corresponding indicators, take the mean
on each history and apply (1)–(2). This proves the
continuation comparison under the stated conditional
bound. All histories in this step are physical ones.
The profile mixtures in the proof below are introduced
only after this step.

## 2. Sharing the actual entries

Use [Free block §§2–4](Uniform2754WorkerThreeFreeBlock.md)
and [Two days §§2–4](Uniform2754WorkerThreeTwoDays.md).
Throughout, a=1/1024. The rows there list all contributions
from one off-center owner. They retain H_i together with
its next direct grant or entry. There is only one possible
alternate bit per owner, since the next steps from either
site stay near the center. Increasing the mass of any
listed category at the expense of silence can only
increase (1) once the shared set is fixed.

There is a detail when removing an entry. It could be
incorrect to grant a fictitious shared hit and then
delete choices of witnesses from (1). The following
mass split avoids doing that.

Let p be the true probability of the shared event for
one initially off-center helper. Set b=a/2 for L=3,4
and b=a/4 for L=2. Only the first profile A of §3
gives mass to that event, with mass b. If the mixture
uses A with weight λ then p≤λb. The event is independent
of the current ranks. In both experiments set aside
exactly p for the common path. Couple the same ranks
and fair centered turns until departure. Once an owner
leaves it supplies nothing else physically in this block.
Dropping its further abstract gains is safe.

On the remaining mass use these unnormalized rows.

* Use A with weight λ, deleting the entire shared mass b
  from that row on both sides. Use the other profiles
  at their original weights. This accounts for 1−λb.
* Add λb−p as silence on the left. On the right there
  is that much of the abstract entry event left. Discard
  all its gains for a lower bound.

The masses now add to 1−p. Every other contributing
category on the left is bounded by the profile mixture
as before. The excess is taken from the silent outcome.
This is valid on the complement of the **true** shared
event because the categories were disjoint before any
normalization. In the two-day case a first entry followed
by departure is still included in the unshared row.

Take products over owners. For each fixed set of common
paths delete the days they cover, shift v by their common
exits, and drop the corresponding warm terms. Any common
silence can be removed entirely. Lower both fees to those
for the remaining n helpers. The products on the right
only decrease. It is enough to compare the residual rows
at each profile choice and then undo the mass splits.
The rank reduction in Free block §4 applies unchanged.

## 3. Profiles and exact products

The ordered sum benefits from tighter bounds immediately
after a peak. In units of a put r=17/32 and use the
following profiles for a specified site at local dates
0 through L. A is the first row in each list. The last
column gives the numerators of mixture weights with
denominator 128.

| L | Rows | Weights |
|---|---|---|
| 2 | (1,r,r), (0,1,r), (0,0,1) | 72, 34, 22 |
| 3 | (1,r,r,r), (0,1,r,r), (0,0,1,r), (0,0,0,1) | 72, 34, 15, 7 |
| 4 | (1,r,r,1,r), (0,1,r,r,1), (0,0,1,r,r) | 72, 34, 22 |

The weighted average is at least 5/9 in every coordinate.
For rates exceeding 5/9 the check of the same denominators
as in Free block §2 finds a single dominating row. For
two days it suffices to observe that each profile here
dominates its counterpart in Two days §2.

For three and four days use the same physical categories
as Free block §3 in units of 2⁻¹⁸. A peak has numerator
256 and an r entry 136. These are divisible by eight,
sufficient for the entry and remaining centered turns.
The first entry of A is removed as in §2. Use 2048^L
as the common denominator for each owner, with the
factor 1445 for a middle word before averaging.

### Counting assignments

Let X count exits off center. Each owner contributes a
linear polynomial. A product state consists of a set S
of days on which to avoid any D and a set T of alternate
letters H_i,C_i on other days. For each day the choices
are unrestricted, avoid D, H, C, or both letters. There
are 5^L states. The coefficient at (S,T) counts all
injective assignments of the letters in T to owners
that supply them, while avoiding every D in S.

With no owners initialize the state to one for T empty,
zero otherwise. For a new owner let A_S be its row
restricted only by avoiding S, and A_{S,b} the part
also carrying letter b. Update by

    P′(S,T) = A_S P(S,T) + Σ_{b in T} A_{S,b} P(S,T without b).

This partitions by whether the new owner was selected.
The same owner may give a D on an untested day. The
restriction to S is used on both terms. There is no
term with two selected letters from one owner. The
[checker](scripts/Uniform2754WorkerThreeFreeBlock.cpp)
updates in descending index order, so each smaller
state on the right still belongs to the old product.

For each U⊆J′ set T to both letters for every i in U.
Sum over S⊆J′ except U with sign (−1)^|S|. This tests
a D somewhere on every remaining required day. Put
the result into B when U contains the last day, into
P otherwise. Inclusion and exclusion here computes a
sum of the positive events in §1. It is not a further
conditioning of their histories.

Use the abstract payment polynomials U₀,W of Carry §3.
At degree n+2 minus the paid exit count the comparison
is the prefix sums of

    X² (U₀ − P) + W − X B.

Relative to the original computation allow ten extra
bits per day. There are at most (1+29·28)^L choices of
direct grants or ordered pairs for an outcome, below
2^(10L). Together with the factor bound and fee scale
in Free block §5 this gives the same biased sign test
without overlap between fields.

## 4. Two days and the first active block

For two days the ordered sum works under either of the
following conditions.

* The three site rates of each off-center helper fit
  profile A. Any nonnegative increasing v is allowed.
* For every possible common exit shift k, including any
  fixed shift, v(k+1)≤2048 v(k).

The [short check](scripts/Uniform2754WorkerThreeWitness.py)
uses mass units of 1/65536 for physical rows and 1/2048²
for abstract rows. In the physical product an owner with
a letter can either be left unselected or supply that
letter once. It adds its direct grants and exit count in
both cases. At the end keep only complete chosen pairs
on required days and require direct grants on the other
required days. This is the two-day form of §3 with direct
grants counted by union.

For each of the two target turn patterns there are
451,360 threshold comparisons on the reduced rows.
Exactly 28 have negative margin, all at threshold one
when only the last day is required and all n helpers
have the third profile, 2≤n≤29. This cannot occur when
all owners use A. In the other case let Δ_j be right
minus left at threshold j. The check gives

    Δ₀ + 2047 Δ₁ ≥ 0,    Δ_j ≥ 0 for j≥2.

The weights of the first two thresholds are v(k) and
v(k+1)−v(k), so the second condition suffices.

### Why the condition matters

Take q=4, t=9 and require only day ten. The target starts
at zero and takes only zero turns. Condition every helper
on starting on center and leaving at day zero, with the
subsequent off-center silent log through date nine. These
are positive whole histories. The sites on date one
are all one. For each owner the sites on date ten range
from 512 to 1023, so there is no hit or entry on either
active day. The positions on date eleven are independent
uniform on [1024,2048), including 1025 and 1026. Choose
ranks failing the centered stay on day ten. This is
possible at digit two of the middle alphabet.

At v(j)=1{j≥1}, (1) is 12a². For each abstract helper
the exit center and last hit are disjoint, with respective
probabilities

    e = 3a/4 − a²/4,      s = 5a/4 − a²/2.

Consequently (2) is

    1 − (1−e)^4 − (1−3a²)((1−s)^4 − (1−s−e)^4) + 3a²/4.

The short check evaluates the gap by this formula and
by direct row multiplication. The ordered sum exceeds
the charge by

    6575636181835002312327363 / 324518553658426726783156020576256.

This example concerns multiplicity. The bound for
occupancy in Carry does hold on these histories.

### Onset

Use the split in [Onset §3](Uniform2754WorkerThreeOnset.md)
with the warm shifts in Carry §4. On the first pair branch
keep the sum over its ordered choices. Drop the failure
of Direct as in Onset. For the active suffix of either
branch use (1) after removing any selected onset pair
and deleting its paid days. The two removed owners cannot
supply an alternate at the end of the block. The abstract
charges in Onset §2 with the warm shift of two still
suffice.

For h=1 this uses three active days. For h=2 each of the
three specified-site bounds at local dates 0,1,2 of the
active suffix is at most 1/1984. There are 1984 possible
initial sites and at most 1,2,4 representatives at these
three dates. Earlier departures remain too close. Since
1024/1984≤17/32, all remaining off-center helpers can
use A. No restriction on the exit jump is needed. For
h=3 use the one-day physical and abstract rows of
Carry §4 with the ordered choices in (1). All 930
thresholds pass.

## 5. Reproduction and limits

Use Python 3.11 or later and the C++20 and GMP setup of
[Free block §6](Uniform2754WorkerThreeFreeBlock.md).
Run from `docs/reduction`.

```sh
python3 -IB scripts/Uniform2754WorkerThreeWitness.py
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 3 --sum-pairs --audit-only
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 4 --sum-pairs --audit-only
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 3 --sum-pairs --jobs 3
python3 -IB scripts/Uniform2754WorkerThreeFreeBlock.py 4 --sum-pairs --jobs 3
```

The Python check compares its recurrence with direct
enumeration of three owners on 216 combinations of
profiles, turns and demands. For the two-day jump test
it prints the least whole-number upper ratio obtained
from the failing rows, 2221. The proof uses 2048.

The C++ audit gives two owners a choice of supplying
each of the two alternate sites on one day. It compares
the resulting product with explicit weighted outcomes
for every required subset, moving the duplicated pair
through the block. The numbers of outcome and mask
checks are 6144 and 65536. The same audit flag works
with the ordinary, extra-owner and carry modes.

The full checks have the following counts through
29 helpers, including the zero row. They cover all
fixed rank types for three days and all 71 relevant
target digit pairs with the joint helper word
distribution for four days.

| Days | Change masks | Histograms per mask | Thresholds per mask |
|---|---:|---:|---:|
| 3 | 4 | 1,623,160 | 335,762,240 |
| 4 | 8 | 71 · 4,960 | 128,186,240 |

The ordered sum avoids conditioning unselected owners on
failure at a named alternate. A selected owner still
carries a site observation. In particular a disclosed
C can return nine turns later, as in
[Reset](Uniform2754WorkerThreeReset.md). These local
checks do not supply the needed conditional continuation
for those returns, pending tests, first pins or the
forbidden day.
