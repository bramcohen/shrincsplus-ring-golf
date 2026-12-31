# Selected suffix counts and actual payments

Conditional pass at 1b319c298 on bramcohen/astra-w21-measure for
ReaderLiveCounts2752 §1 with ReaderSuffixCharges2752 §§2–3. This
covers 4.4.1 with its nine children, 4.4.6.1 and 4.4.6.3 with its
price check. Use the actual suffix of length N = Q−6 throughout.
Keep the installed tape, gate and pre-answer snapshot at every index.

## Grid counts

A sufficient statement, with ind valued in the rationals, is

    ∀ (N : ℕ) (p : ℕ → Prop),
      ind (∃ i < N, p i) ≤ ∑ i ∈ Finset.range N, ind (p i)

Each term is nonnegative by cases. If there is no witness the
left side is zero. Otherwise take a witness j, use mem_range on
its bound and single_le_sum at j, and reduce both indicators to
one. This includes N = 0. Apply separately to HitDQ, HitMid and
HitUp with all parameters in ReaderGrid2752 fixed before taking
the sum. These are hD0, hM and hA at a usable copy. There is no
claim of at most one hitting index. The same termwise argument
gives d0, m0, a0 and z0 on usable copies, the last with the
predicate kind i = some middle. On unusable copies set all these
counts and fees to zero.

The hJ field has no column parameter. Define Jx on the usable
subtype by the cast of J of the states in that very field. Extend
by zero. Then hJ follows by reflexivity and j0 by nonnegativity
of a cast natural or zero. This avoids choosing any distinguished
column to define Jx.

## Identifying the column counts

For every column use the simultaneous classifier with First as
the first branch. In Uniform2752PlayerPathPolicy the predicate
requires both Form and a cache miss on an ask and is false on
every other snapshot. Only that branch returns seed. On the
same suffix states, for each i : Fin N the indicator in liveJ
therefore equals ind (First (snaps i)). Apply Fin.sum_univ_eq_sum_range
backwards and sum the constant one over the filtered univ. Its
cast cardinality is precisely J by the definition at line 177.
Thus every column gives Jx under the common suffix premise.
Equality of the numbers of queries alone would not suffice.
One ask for a form with a cache miss and one with a cache hit
both have length one and give counts one and zero.

## Paying only actual fees

For arbitrary actual fee function paid : ℕ → ℚ it suffices that

    (∀ i < N, 0 ≤ paid i) ∧
    (∀ i < N, ∀ k, kind i = some k →
        (actionTable2752 k.row).fee ≤ paid i)

to bound the left side of budget_of_kinds by the sum of paid over
range N. In ReaderLiveFees2752 the equality at the start of that
proof follows by distributing the five sums and using stepCharge_split
at each index. Take the sum of the following pointwise inequalities.
For none, stepCharge is zero. For some k use charge_le_row followed
by the second premise. In declaration order seed, deep, guard, low,
middle, upperI, upperS and suffix use 6, 2, 8, 7, 1, 9, 10 and 6.
Both uses of 6 pay floorQ. The middle coefficient here is readerGamma'
even though the separate mean inequality uses readerGamma.

Equivalently use budget_of_kinds with the row of each some and a
zero-fee row on none. Check the resulting rowFee against paid
before using transitivity. An inactive step with paid zero and a
nominal row 6 shows why replacing paid by the full nominal fees
without that check fails. On a dead copy all five terms vanish.
The actual row match, physical replay and the three probability
inequalities are separate inputs.

For 4.4.4.5.2 and 4.4.4.5.2.1 the stated exclusion bounds 24 and
4 suffice since 4 ≤ 24. Under the supplied component bound by the
integer square root, indices strictly below 616, 274 and 211 have
components below 25, 17 and 15 respectively. A second projection
from below 25 gives a component below 5. Removing an examined
selected index before taking an image leaves at most 24 or 4.
This argument requires indexing by distinct indices at one site
and degree. It does not establish that indexing for the physical
requests or the stability of any class under replacement.
