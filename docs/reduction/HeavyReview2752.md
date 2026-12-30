# Heavy rows at 2,752 bytes, second reading

I used main at `4b949e11e`, [FinalDate](FinalDate2752.md),
[RetainedContact](RetainedContact2752.md) and [RetainedRows](RetainedRows2752.md).
The primary targets are the last two arguments of
[heavy_of_retained](../../src/Uniform2752LargeRetained.lean).
[RetainedH1](RetainedH12752.md) already records numerical comparisons
conditional on the schedule estimates. This review checks the later
contact and final-date arguments against those estimates.
For the history interface I used the [cited development at af03faba05](https://github.com/bramcohen/shrincsplus-ring-golf/blob/af03faba05a079265e086eca4058e761332cdea9/src/Uniform2752LargeFirstShiftCost.lean).
Here **verified** means a paper implication from the cited lemmas, or an
exact computation as specified. I did no Lean build. The underlying
coverage books, frame lemmas and tariff construction are inputs to this
review. I give the limits of the numerical cross-checks below.

**Verdict.** Both paper comparisons hold under the cited inputs.
All 408 H3 cells match their installed ceilings, for 114961936 ticks
with no room. H2m uses 9278169 of 9286386 ticks including spill.
The physical instantiations and arithmetic certificates still need Lean.

## H3

**Verified, physical split.** The summand includes the unit cap once.
In [partition](../../src/Uniform2754ChainRepairPhysicalClasses.lean)
the residual term requires j < 34. For j = 36…39 the ordered predicate
holds for the first eight labels. Apply outerDraw to these labels,
regionBound inside the average, then reindex and folded. For j = 40…43
use closeOuter on the whole event and guardAt at fixed target, then
bySize. Consequently the split by degree in the second case is of
the upper charge only. Summing before regrouping at 11 is essential.

**Verified, joint census.** Restricting the fee in [DeepJointCensus](DeepJointCensus.md)
preserves the label and tests. Within a bucket the surviving regions
still inject by pattern, and on each covering trace the fee is unchanged
by patOf_C_eq. This proves the restricted average bound. Positivity of
the restricted tariff supplies original legality. On a positive terminal
completion, Core.center and decoded_C identify the center count with c.
The terminal indicator for that c is therefore one, and the original
terminal_price applies. On a zero completion only nonnegativity is needed.
The backward invariant is the allowance inequality for **every** coherent
frame of the restricted tariff. The nonnegative continuation clause of
frame_step propagates it. At the root, step_bound and linear collection
telescope to the joint numerator. Merely summing that numerator over c
would lose the information needed by the two shifted prices.

**Verified, pruning.** For the [fold](../../src/Uniform2754LatePrefixFold.lean)
compare layers before reset, completing absent keys by zero. Reset is
deterministic and the two versions of an edge have the same multiplier.
If several sources reset to one key, retain each source through its own
rounding. Write p for pending and weight mass by 1+4p. At a fixed
thinning and mode:

* Idle contributes at most one. Direct skip and join give two halves
  of the near rate. Skip and leave give at most three halves of the far
  rate. In both classes total is bounded by size times the nonvirgin rate.
* For pairs, summing size(a) times (size(b)−[a=b]) gives at most n(n−1).
  The two rates are at t+1. These are the only children weighted by five.
* Subsets of l active positions and binomial multiplicities for the
  other k−l centers sum to 2^k before restrictions. Mode sums divided
  by four are 1, 5/4 or 18/4, at most 1+4p. Closing prices are at most
  one. At j only idle survives.

This gives exactly g_t in FinalDate. Before a move there are at most
nine masks, each with one of seven positive three-bit values and either
status. Padding with one null type gives C(23,9) multisets. Including
counts, flags, pending and group gives at most 256(n+1)^2 C(23,9) keys.
Even at reset there are at most 512(n+1) thinnings, three modes and
eleven moves per source. The allowance for ceiling differences is
therefore 5·33·512·256·(n+1)^3 C(23,9). With zero incoming difference
and zero discard no allowance is needed. Otherwise, applying
ceil(x)−ceil(y) ≤ x−y+1 per edge gives the stated recurrence. Each
terminal state has one center count and one recent count. At a boundary
only mid can vary by one, elsewhere only high can vary by one. Thus
the missing sum over all profiles is at most twice the weighted loss.
This proves the 2 E₀ K* allowance separately for each price.

**Verified, inventory and terminal.** Factor the reserves out before
bounding selections. The count of old lanes includes unused lanes.
An old release has lag at least eleven, and readiness of any released
lane forces lag at least nine since 5·256 < 2049. At 44 the away factor
cancels the divisor of fresh for a noncenter. Reinsert only selected
noncenters, whose normalized constants are at least one. This allows
the permutation of rates in the elementary symmetric sum even at
j = 39, when the center constant vanishes. Sending the profile to
(n,3,1) increases the sorted rates and the noncenter factors at fixed
c. Take separate maxima in c for the two shifts.

For the last four tests, expansion in powers of Y−1 must precede
bounding. At X=Y=1 only the empty test survives, with factors
15+1 and 81+15 in units of 2025. Thus total mass after scaling is
A·6^t. The large-row bound follows by monotonicity in the final center
count and a maximum over all five test counts. For small rows the
independent calculation checks nonnegativity after signed inversion.
The coefficient of the remaining labelled slots includes (r−v)!.
The carry shift increases the largest index sum to 46.

**Verified, paths and tail.** At site x and half-width s the only
possible midpoint in that generation is 2s floor((x+s)/(2s)).
Require its clipped left endpoint to exceed the previous test site.
Advance to the exclusive right endpoint, replacing the previous test
by x. This counts each full path once. Shorter templates embed by
keeping the same generations. Carrier40.offFee is zero at j = 39 and
otherwise subtracts 1/D only at generation zero. Carry contributes
2^g/D. At stop 44 sizeFactor doubles precisely degrees at least 11.
At 40 the remaining class has H = 6…9, so trim is false and the
realizing list witnesses its own inclusion in Population.upper.
For fixed template, distinct labels cost at most d! e_d after extracting
the reserve and denominator. The prior is exposed at j+1, so afterLeaf
uses min(1,2n/2^H) once. This gives (3), independently of the carrier
calculation for the first eight degrees.

## H2m, by section of RetainedContact

1. **Verified, fixed summand.** Keep the timeline, initial set, offsets
   and target fixed in the cap premise of covers_histories. Expand
   age_joint before bounding. A marker occupancy indicator is redundant
   only with its label witness present. Keep different picks separate.
   The first nonzero oriented bit gives the free case. Otherwise the
   near A has one specified bit in each of the two alternatives. In
   the arriving alternative it names one of the m arrivals. In the other
   it gives an immediate release. Charging both an extra label and an
   independent A bit would invalidate this identification.

2. **Verified, transport.** The state of a run is its start and first
   differing direction, with 4 for survival. Its read interval includes
   the difference. After divergence the signed displacement cannot cross
   zero or reach the modulus in the remaining block. Thus one helper
   contributes at most one run per block. For a fixed order there are
   2^(4−L) completions of a read interval of length L, also for L = 0
   on a fourth-turn arrival. Their reciprocal weights give 2^L/16.
   The rank and evaluated mask are constant over these completions.
   Count pairs of order and draws even for equal draws. Exactly the
   additional arrivals have l! orders. Entering labels use their fixed
   listing and the forced label has no ordering factor.

3. **Verified, per-history charge.** In the relaxed process, survivor
   names are reconstructed by relisting the survivors of the prescribed
   runs. Ignore unrecorded visits consistently. Every original summand
   has one such continuation for its chosen orders. Keep the mask
   equality through this step. The 2^−L factors in (3) then cancel
   precisely the factors of §2, leaving one incoming bit per additional
   arrival and β for the near alternative. This also works for m = b = 1,
   where the additional-arrival factor is one. If m = 0 and b = 1
   feasibility kills the term.

4. **Verified, matching.** Induct on the unprocessed requests uniformly
   in a compatible prefix, exposing no unneeded suffix directions.
   Restricting initial owners costs π_S. Subtracting D distinct fixed
   names from the basic sum is valid since L_s/q ≥ 1. A booked edge
   fixes the former name and requires its record still to be current.
   A new prescription consumes the record even when its site becomes
   another tail. At lag ≥ 11 the ceiling of 2^v/2049 is at most 2^(v−11).
   Below that lag the reachable residue occurs at most once. At the
   guard the two possible excess exit turns are in the same capped
   block, so 3e bounds their combined charge. Keep the non-arriving
   near A release outside this count.

5. **Verified given the cited site and tariff bounds, elimination.**
   For the least remaining root there is no incoming matching edge.
   Fix the later matching and which of its nonheads receive edges from
   this root. First apply (4) to distinct tails. Dropping injectivity
   afterwards factors the remaining sum over heads. Summing the subsets
   adds an increment to each original nonhead price, leaving its
   deduction on the basic term alone. Multiplying the defining inequality
   for F by the product of the t_w gives the prescribed-subset bound.
   The last three flag bits track actual later misses through 35, even
   when their fee is erased. The immediately preceding block is too
   close for an ordinary excess, so the A index drops bit zero.

6. **Verified given the cited first sieve, simultaneous donors.** The
   image bound after the last real turn uses only set doubling. For
   ordered small witnesses, after a selections the residual weight is
   at least c₀−8a. Summing the next normalized choice is at least one
   whenever it is needed. Endpoint discounts can be restored once per
   tail before relaxing the matching. Deleting named large interiors
   keeps the endpoints and gives at least one private four-cell unit
   per deletion. The remnant plus the named insertions determines the
   original list. Small places instead contribute a falling factorial,
   since their order matters. The maximum over completions must be
   taken before summing over erased coordinates. The replay checked
   850 depth bounds and gave the lag-nine direct maxima 15 and 403/15.
   At ten the increments are 10−7 = 3 and
   ceil(22+26·31/15−13) = 63. Both guard flags receive the correction.

7. **Verified given the cited positive cover, target averaging.**
   Restrict by counts and exits on the original event. Thin to private
   cells before selecting witnesses. Capping a positive monomial at
   one is safe on indicators because an active capped term pays one
   on its own. At fixed change, xor by the target-direction difference
   is an involution between the two history sums. For d > 0 the masses
   are 2^−a for a = 1…d and two copies of 2^(−d−1), summing to one.
   This recovers the front mixture without conditioning on a successful
   choice of marker.

8. **Verified, guard and exact masks.** Four private bits require at
   most four additional names. The ordering divisor is n! even for
   repeated offsets because the names are distinct. The finite site
   test in EarlyWords.check_sites scans all 512 suffixes and both
   possible parent bits. It excludes the tested offsets for retained
   date-45 tips. Take the minimum with the unguarded bound after summing.
   For an exact miss set R, intersection counts have indicator [I ⊆ R].
   Inverting at M gives zero unless M ⊆ R, and otherwise
   (1−1)^|R∖M|. This is exactly [M = R], separately at each survivor
   count. The compulsory factor is U_(i+1), replacing one summed
   arrival factor. At i = 3 it is 16 N Y, so this label survives with
   certainty without resolving a turn in this block.

9. **Verified, bracket and direction of rounding.** C+m−h counts exits
   by telescoping, with the forced arrival already in m. At width 32
   no adjustment is made. Fix the endpoint tariff on both limits, so
   on expansion the two products differ only by nested path indicators.
   This permits the same upward word enlargement on both sides.
   Then round the outer backward action up and the inner one down.
   The two-component recurrence follows by expanding paths with zero
   or one change. In particular the changed block acts on an ordinary
   continuation and cannot introduce a second change.

10. **Verified as a reduction, separate from H2m.** Removing the first
    slot leaves only ordinary runs and no forced label. With the sweep
    caps the maximum adjusted exit is at most max(29,15+14,12+14).
    Repeated-variable reduction on indicators and the stated h inequality
    give (4) by multiplication for nonzero denominators. The constant
    alternative has no tails. **Verified numerically** on all 78 live
    rows by summing the upper component of
    [sweep_bracket](scripts/Uniform2754WorkerThreeRetainedH12752.py)
    over NEW at shifts 112 and 176. After multiplication by 2^176 u^q
    the results matched nineNumerators at af03faba05. For each row I
    checked 1001 times this numerator against 1000 times sweepNumerators
    at the same revision, then checked W times the enlarged price plus
    weighted spill against sweepTicks on main. The cap sums by width
    are 1199707, 4037459 and 47150. These H1 rows are separate from
    the middle comparison.

## Exact replay of the retained rows

**Verified.** The 51 unsplit middle ceilings from
`Uniform2754WorkerThreeLarge.middle_row` agree individually with the
three columns of [LargeOriginalCaps](../../src/Uniform2752LargeOriginalCaps.lean).
I used the following commands from the root. The rank check extends
EarlyCheck.check_laws to include all four forced positions in book 3.
Its polynomial evaluation and the iterative coefficient arrays share
the projected word profiles. The two calculations agree on all 904,112
rounded mask coefficients. The largest unrounded coefficient is bounded
by N (16N)^(C+m) 4^m. For the top book m = 0, for the second C ≤ 18,
and for the remaining books C ≤ 12. With m ≤ 14 these bounds fit
strictly below the 600-bit base.

```sh
python3 -I -B docs/reduction/scripts/Uniform2754WorkerThreeDeepFull.py
python3 -I -B - <<'PY'
from pathlib import Path
import sys, re, ast
from math import ceil
sys.path.insert(0, str(Path('docs/reduction/scripts').resolve()))
import Uniform2754WorkerThreeLarge as L
import Uniform2754WorkerThreeEarlyCheck as E
import Uniform2754WorkerThreeEarlyBlocks as B
total = 0
for book, support in [(0,0),(1,8),(1,12),(1,14),(2,15),(3,15)]:
    for f in [-1] + [i for i in range(4) if support >> i & 1]:
        for x,y in zip(E.rank(book,support,f), B.law(book,support,f), strict=True):
            for a,b in zip(x,y,strict=True):
                for row,z in zip(a,b,strict=True):
                    assert sum(v << (B.FIELD*i) for i,v in enumerate(row)) == z
                    total += 16
assert total == 904112
w = L.early.weights()
text = Path('src/Uniform2752LargeOriginalCaps.lean').read_text().split('def middleOriginal')[1]
caps = [ast.literal_eval(t) for t in re.findall(r'\[[0-9, ]+\]',text) if t.count(',') == 16]
assert len(caps) == 3 and sum(map(sum,caps)) == 9286386
for n in range(29,46):
    for k,u in enumerate([16,32,64]):
        assert ceil(w[u,n]*sum(L.middle_row(u,n))) == caps[k][n-29]
PY
```

DeepFull compares the backward calculation with a forward marking of
the bracket on the same tariffs. At (32,29), in millionths of a tick,
the lower old quote less both upper new quotes is

    106434115835 − 62654442015 − 14320388608 = 29459285212.

The saving applies inside the old upper estimate. It reduces the
original ceiling 1397158 to 1367699. The middle sum falls from
9286386 to 9256927. Adding the separately recomputed spill 21242
once gives 9278169, leaving 8217. The same comparison on the early
bracket gave 1518252 whole ticks. I did not regenerate the other
early rows.

## Exact replay of the final dates

The [independent price checker](scripts/heavy_review.py) runs with

```sh
python3 -I -B docs/reduction/scripts/heavy_review.py
```

The replay runs without Boost. With a C++17 compiler supporting
128-bit unsigned integers, it uses the prefix helper with checked
eight-word weights. For the signed rank sum, accumulate the positive
and negative parts separately, subtract once and compute the rounded
48-bit quotient by binary division. Overflow or underflow stops the
check. Without a compiler, or with `--python`, it runs the reference
transition on every retained key using Python integers. Both paths
discard before reset, charge pending drops fivefold, and emit the
same center-indexed transcript format including trailing spaces.
The Python path is substantially slower. The [manifest](replay.toml)
retains the original four-line output digest.

It reads the weights, alphabet, invoices and installed caps directly
from the source. It shares the grouped prefix generator with FinalDate.
I checked the C++ transitions against the fold definitions, including
the pre-reset discard, separate rounding of repeated subsets, ordered
pair slot decrement and joint finish. The supplied Python comparison
`fold.compare(program, centers=True)` matched 72 initial, 846 internal
and 72 terminal probes, with 27678 positive outputs. These are probes,
so the raw census remains a shared dependency.

From the transcript the checker recomputes the loss with denominator
2^96, the last-alphabet rank intersections by direct strict comparisons
on projected digits, signed direct rows, terminal convolution, forward
interval counts, selection coefficients, both shifted prices, tail,
and all nine ceilings. I ran the grouped generator separately, checked all four parameters
of each request against specs(), and streamed its rows into audit().
The four disputed date-37 cells give 2589,
770, 1051 and 417 in FinalDate order.

**Verified.** All 408 sums agree cell by cell. The eight subtotals are
39501586, 20972593, 11118340, 8579399, 16184995, 8411261, 5758921
and 4434841. Both SHA-256 digests (raw rows and nine-price transcript)
match the deep_final entry in [the replay manifest](replay.toml).
No change to dateCap is indicated.

### Smaller terminal calculation

At stop 44 the terminal invoice vanishes outside i+b ≤ 4. Every branch
keeps or increases i+b. By induction on remaining factors the same
vanishing holds at every earlier node. At equality only the constant
branch can contribute. After expanding the c centers by the binomial
theorem, keep only i ≤ min(c,4−r) for shift r. This preserves the
value for every input, so it also preserves the maxima used for loss.

I compared both recurrences at every 40 ≤ j ≤ 43, 29 ≤ n ≤ 45,
0 ≤ c ≤ a ≤ n and r in {0,1}. All 102408 values agreed. The number
of distinct cached noncenter states dropped from 229172 to 14860
and the number of center summands from 1407328 to 420444. These
are counts in the checker. Kernel timing is unmeasured. Do not apply
the cutoff to the stop-40 table.
