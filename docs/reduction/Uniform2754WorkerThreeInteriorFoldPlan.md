# A Lean plan for the grouped interior bound at 2,752 bytes

**Paper plan.** Prove the single inequality
`totalCost exactRows ≤ 4271/2` in µG. Use the extra room
to check one first date, branch and exit limit at a time.
[InteriorFold](Uniform2754WorkerThreeInteriorFold.md) gives
a tighter numerical target for the same sum. The physical comparison
and the finite calculation still need Lean proofs.

The proposed cap leaves 49,852 ticks. The [separate ceilings](#6-whole-ticks-for-separate-cases)
use 13,327 of them. The [positive mask calculation](#small-counts-without-packed-subtraction)
removes packed subtraction from the small-count obligation.

## 1. Start at the consumer

[`splitTotal`](../../src/Uniform2754ChainPhysicalInvoiceSplit.lean#L33-L38)
identifies the sum with the actual triple, other and gap costs.
[`Prices.low`](../../src/Uniform2754ChainPhysicalInvoiceBudget.lean#L31-L42)
takes only the sum on this line. Apply it at `exactRows` and
`exactValid`, with three entries adding to J, the late entry L
and the two retained entries adding to F. If a statement asks
for class witnesses, take Y, C, G to be the three actual totals.
Then the three comparisons are reflexive and `splitTotal` gives
the bound on Y+C+G. There is no estimate of the three costs at
independently specified caps. In particular `physicalLow` takes
stronger premises when those entries have already been fixed.

### Allocation

Let F pay the retained table before its allowance, J the joint
interior sum and L the late edge. The [joint input](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752TopInputs.lean#L69-L79)
and the [composed input](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752TopInputsComposed.lean#L101-L120)
at `efbd8bc74` both require J ≤ 2,034. Here T = 2²⁰
ticks per µG.

| Choice | F cap | J cap | L cap | Room on J in ticks |
|---|---:|---:|---:|---:|
| [Interior](Uniform2754WorkerThreeInterior.md) at 2,132,570,680 ticks | 1,533.5 | 2,034 | 1,144 | 232,904 |
| InteriorFold at 2,239,184,196 ticks, same caps | 1,533.5 | 2,034 | 1,144 | −106,380,612 |
| **InteriorFold, proposed caps** | **1,432** | **2,135.5** | **1,144** | **49,852** |

Move 101.5 µG from F to J. The [Walk alternative](Uniform2754WorkerThreeFourReceipt.md#terminal-part-and-conclusion)
prices F at 958.914184783 + 105.096406426 = 1,064.010591209,
with 367.989408791 left under the new cap. That is conditional
on the table and terminal proofs. Keep the 0.123 outside F.
The [table and late implications](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752TopInputsComposed.lean#L36-L57)
still apply. In particular the late row inequalities would give
L = 864,437,447/T, within 1,144. The inequalities remain inputs.
The tighter Interior route can instead use
[`hM1_of_joint`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752LocalFourHM1Joint.lean#L21-L35)
as written. Changing exit limits alone would need new prices
and a new sum. Keep the existing grouped calculation.

### One new implication suffices for the arithmetic

Take a sheet S with `S.scale = 5713/4002`. Prove `hM1` from
these four inequalities. Both allocations imply the last one.

    retain    ∑ i : Fin 26, retainedAt i ≤ F + 123/1000
    joint     totalCost exactRows ≤ J
    late      lateSum ≤ L
    balance   F + J + L ≤ 4711.5

1. Rewrite `joint` as `interiorSum ≤ J` by `interiorSum_eq`.
   [`deep_le`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752LocalFourM1.lean#L23-L41)
   applies `lowBill exactValid` with precisely the joint use above.
   Supply `lo = 4720822/1000` using
   F + 123/1000 + J + L + 9199/1000 ≤ 4720.822. This inserts
   the retained allowance and layer zero once each.
2. Add [`paired_candidate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752M1.lean#L70-L74)
   and unfold `lowCharge`. Keep the two scale factors distinct.

       (5713/4379) · 2786.815191 + (5713/4002) · 4720.822
         = 108096324908263 / 10419000000 < 10375.

3. Apply [`hM1_of_lowCharge`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752LocalFourHM1.lean#L19-L29).
   The conclusion is `10^6 * (5713/4002) * tableCost repairRate ≤ 10375`.
   This follows the [existing cap proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752LocalFourHM1Caps.lean#L21-L40)
   with just the balance input generalized.

To use the new allocation, start below the theorems with the
fixed 2,034 cap.
Follow [`security_inputs`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752SecurityInputsNarrow.lean#L56-L67),
using the same sheet (scale 5713/4002, all other entries zero).
Pass the new `hM1` to [`Narrow.security_images2752_rankStep`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752FinalPProductRootCostV5N.lean#L106-L120)
with the existing rank assumption, reader family, heavy proof and
keygen floor. Apply [`images2752_certificate`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Assembly2752Limits.lean#L94-L99)
to that security result with the same honest evidence. A wrapper
can reuse the compositions of `top2752'`, including the trivial
cover, with the joint argument and new balance. The old `hJ`
does not follow from the grouped bound.

## 2. State the 75 obligations on the actual tickets

For k in `Fin 3`, put u = 16·2^k. For i in `Fin 28`, put
q = i+1. Define Eⱼ by [`deepAt j`](../../src/Alias29ContactsPartition.lean#L15-L34)
at k,q and D by existence of such a j in 1,…,27.
Use the [`prob` and `weightW` definitions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752LargeCut.lean#L35-L48)
at these indices. The first bookkeeping lemma should be

    T · totalCost exactRows = Σ_(k,4≤q≤28) W(k,q) · prob q D,
    W(k,q) = T · 10^6 · weightW k q.

Unfold [`cost` and `served`](../../src/Uniform2754ChainRimPostLagLoad.lean#L11-L21)
and [`inRange`](../../src/Uniform2754OrdinaryHistorySplitThree.lean#L30).
Drop zero terms. Use [`commonPrice`](../../src/Alias29Normalize.lean#L24),
[`avg_mul`, `prob_sum`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752LargeCut.lean#L45-L104)
and [`firstUnique`](../../src/Alias29ContactsRepair.lean#L160)
for the **restricted**
sum of indicators. The unit cap comes from `occurrenceCost`
once. `unionProb` in LargeCut includes all 44 dates.

For each pair let A mean the permanent limits on the *actual*
center runs and arrivals. The row to prove is

    W(k,q) · prob q D ≤ spillTicks(k,q) + Σ_(a in cases(k,q)) ticks(a).

Split D into its part off A and its part on A. Use
[`weightW_nonneg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752LargeCut.lean#L143-L146).
For the part off A reuse [`notA_spill`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752SpillWire.lean#L64-L100)
at u,q. Supply these sets of helper tickets for each fixed target.

| Event for one helper | Number of tests | Hits causing overflow | Marginal bound |
|---|---:|---:|---:|
| Center at 0 | 1 | 34 | 1/u |
| Center at 4 | 1 | 19 | 1/(16u) |
| Center at 8,12,…,44 | 10 | 13 | 1/2048 |
| Arrival in a four-turn block | 11 | 15 | 1/1024 |

Prove the marginals from the consecutive owner intervals and
the arrival bit, and prove that the sets cover a failure of A.
A helper arrives at most once in a block. Count a compulsory
arrival too. The 34-hit event is empty for q ≤ 28. Use
`spillTicks = ⌈W · spillS u q⌉` once per pair. The checked
[high-load sum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/efbd8bc745db3040c9c856434111ace3784c1a5c/src/Uniform2752SpillRows.lean#L33-L45)
has a different index set.

For D on A use a nonnegative schedule sum for each case a.
The branches are representations and can overlap. Prove domination
of the indicator by their sum before averaging. A case has one
branch, date j and first covering limit e. The remaining sections
describe the lemmas needed between this assertion and a tick bound.

## 3. What the schedule proof must supply

Work over exact rationals with finite sums and nonnegative
coefficients. The following are proposed interfaces between proofs.
Each must be derived from the actual tickets or included as an
explicit hypothesis of an intermediate result. In one block
write c and h for the entering and ending center counts, and eₐ
for its exit limit. Each block contains four turns.

* **Product law.** Transport the target and each labelled helper
  along [`draw`, `drawSite` and `sameEnd`](../../src/Alias29ContactsDraw.lean#L26-L75).
  Eliminate the unused coordinate. Keep a single target rank word
  for all runs of a block. Distinct runs within that block use
  distinct helper labels. Reuse across blocks has fresh ranks.
  The two final turns are in the column coordinate.
* **Coverage.** From regularity and `First` obtain the unresolved
  bit at j. Require D or O at an earlier unresolved slot and the
  D, O or positive cover of [First §5](Uniform2754WorkerThreeEarlyFirst.md#5-a-smaller-charge-for-later-roots)
  at a later one, except the one possible free slot. Keep its
  actual mask bit. Count permutations of extra arrivals and
  distinct guard witnesses before inserting reciprocal factorials.
  Drop negative information only after this pointwise inequality.
* **First-marker sieve.** [Interior §3](Uniform2754WorkerThreeInterior.md#3-first-witnesses-and-the-date-limits)
  needs the depth-nine gap bound through date 43 and
  [`injectiveMarks`](../../src/Alias29ContactsMarkDistinct.lean#L51).
  Prove the enumeration covers each minimal set, including
  incomplete sets. Check the ordered small-site weights, the
  legality of the chosen order before prescribing heads, and the
  outgoing inequalities for all final sets after erasures. It
  suffices to certify a legal order. The falling products use
  positive parts even when the price is below q. Return seven
  coefficients for no near endpoint and ages z = 0,…,5, padding
  the unused ages on triples with zeros.
* **Label matching.** [Interior §4](Uniform2754WorkerThreeInterior.md#4-which-labels-can-be-subtracted)
  requires a backwards bound for **each feasible prefix** of the
  assignment order, with at most one incoming and one outgoing
  excess per occurrence. Deduct c+i for extra arrival i starting
  at zero, c for a slot before j and h for a slot after j.
  For h, prove that moving the same-block, post-j requests past
  later arrivals crosses distinct labels and preserves the last
  prescription of each label. For first markers split at date
  4⌊j/4⌋+10. Deduct c through that date and (c−eₐ)₊ after it,
  then deduct the earlier first labels. Keep the whole excess
  at a matched head.
* **Guard.** Prove the separation at dates 44 and 45, including
  j = 27, z = 5 and the lag-ten allowance. Use
  [Sites §5](Uniform2754WorkerThreeEarlySites.md#5-final-column-and-ordinary-words).
  For each common target column prove that mask union 15 is
  equivalent to the [guard](../../src/Alias29ContactsGuard.lean#L148-L159).
  Convolve the 1,020 center columns and the 6,120 offset-column
  choices by bitwise union. Let D(c,h) sum full-mask counts over
  the target with c centers and h other witnesses. For a common
  noncenter offset price g/2048, the terminal price is

      min(1, Σ_(h=0)^4 D(c,h) (g/2048)^h / (1020^(1+c+h) h!)).

  The six offsets are already counted. Prove that dropping the
  guard gives the alternative bound 1 at that fixed state.
  Establish the position bound uniformly in the target column
  before averaging the tests.

After the matching expansion, eliminate roots in increasing
order as in [Interior §5](Uniform2754WorkerThreeInterior.md#5-prices-using-three-earlier-masks).
For each fixed incoming flag the ordinary inequalities must
hold for **every** permitted subset of outgoing heads, including
the empty subset. The one-factor deduction needs a nonempty
monomial on every feasible term. Deal separately with a zero
maximum before dividing. Take the coordinatewise maximum of
outgoing prices across flags. An ordinary root t reads only
earlier donors, since its last request is by t+9 and the first
ordinary lag is ten. Retain the special first-root and guard
allowances independently of the flag tests.

## 4. A recurrence with an induction statement

Start with the exact sum over expanded paths under one fixed
case's prices. The first supported date is s₀ = 7−k. Use
j = s₀−2,…,27 on triples and 1,…,27 otherwise. Prove excluded
triples impossible by their ages zero and one. For each q
take 1, 2, 3, 6, 12 strictly below q and append q.
Use the first limit e covering all nine tested blocks. The last
limit suffices because each helper has at most one run per block.

### Exits

Write c for entering centers, m for extra arrivals, b′ ∈ {0,1}
for a compulsory arrival and h for survivors. Check m+b′ ≤ 14
and the boundary caps on c and h. Prove h ≤ c+m+b′
before computing the natural subtraction d = c+m+b′−h.
The separate immediate exit case is in the first allowance.
For block b the current bound is

* e+2 in block zero at width 16,
* e in the other tested blocks b ≤ 8,
* 33 for b = 9,10, which is unrestricted under the count limits.

For e after the first use the previous endpoint with the same
width rule. Mark a transition if d exceeds that previous bound.
At the first limit mark every transition. In all cases require
d within the **current** bound. Compute prices, including the
first price, at the current e for both components.

Let V count the permitted suffix and E the part with a marked
transition. Apply this definition to the exact paths, before
any relaxation that replaces two continuations by a maximum.
At the guard use (guard,0). A transition of weight w with suffix
(v,a) contributes

    (w v, w v)    when marked,
    (w v, w a)    otherwise.

Prove this by splitting on a mark here or in the remaining
suffix. At entry take E alone, including for e = 1 since at
least one block is traversed. Thus each retained physical path
is admitted at exactly one e within its representation.
No order comparison across separately priced bounds is needed.

### Flags and the one possible change

At entry f records the preceding three blocks, most recent in
the low bit. Put f′ = (2f+y) mod 8, where y records any
unresolved slot in this block through date 35 other than j.
Free slots count.
Starting at zero gives f < 2^min(3,b) through block nine,
then f in {0,2,4,6} at ten and {0,4} at the guard. Prove
the flag reduction for arrivals (ignore bit zero) and for the
guard (keep only bit two) by the possible donor lags.
The latter uses site prices at flags 3 and 7.

Use one ordinary suffix and one suffix per possible *single*
change. A change frees j+δ or forces its arrival, for δ = 1,…,6
(only 1,2 on triples). A change in the current block uses the
ordinary continuation. A future change takes the ordinary
transition into its own continuation. An unsupported forced
day has weight zero. At block ⌊j/4⌋ join these and the plain
term **before** rounding. For age z, free δ ≤ z+1 has mass
2^−δ. Arrival at δ = z+1 and immediate exit each have mass
2^(−z−2). The latter joins the plain term, as does absence of
a near endpoint with mass one. These masses sum to one per
age. This also covers j at the end of a block. No change
remains in earlier blocks.

### Grouped counts

For each boundary b set K₀ = 29, K₁ = 7 and K₂ through K₁₁
equal to 4. Write i_b(c) = min(c,K_b) and
s_b(c) = 16^max(c−K_b,0). At zero store only 0,…,28.
At four the true maximum is 18 and from eight it is 12.
For each allowed flag and suffix choice prove **both**
inequalities, with hats denoting stored integers,

    V_b(c,f) ≤ s_b(c) V̂_b(i_b(c),f) / 2^200,
    E_b(c,f) ≤ s_b(c) Ê_b(i_b(c),f) / 2^200.

At the guard take the maximum scaled quotient over each fiber
of i and round up. In a transition multiply w by
s_(b+1)(h)/s_b(c). The next induction hypothesis now gives the
required factor exactly. Sum over h with the same output index.
For a grouped input sum also over all c in the fiber. Its terms
are nonnegative and include those for each individual c.
At the join take a **separate maximum for each first coefficient**
over c in its fiber, before the dot product. This avoids any
assumption that the sieve chooses a common order or that the
continuation is monotone in c. The implementation points are
[`advance`, `terminal`, `first_terms` and `value`](scripts/Uniform2754WorkerThreeInteriorFold.py#L252-L346).

## 5. Integer checks for one transition

### Small counts without packed subtraction

Use this when c < K_b and m < 5. For a fixed target rank word
of [radix n](../../src/Alias29Paths.lean#L12-L15), tabulate a
single run by its **resolved** mask and survivor bit. The
[union calculation](scripts/Uniform2754WorkerThreeInteriorMasks.py)
uses only nonnegative counts.

* A run starts at local turn r = 0 for an entering center or
  r = day+1 for an arrival. For a helper word count its outcome
  among 16 turn strings, padding the r unused turns freely.
  A first divergence at d in r,…,3 resolves d and leaves
  2^(r+3−d) strings. Survival has 2^r strings. On earlier
  following turns from r mark precisely digits at least the
  target digit. For r = 4 all 16 strings survive with no win.
* Combine records by mask union and addition of survivor counts.
  The identity is empty mask and zero survivors. Induct on the
  ordered list of runs to prove exactness. Sum over supported
  days for each undated extra and over the **one** common target
  word only after the products. Complement the final four bits
  to obtain the unresolved mask. With c entering centers, m
  undated extras and b′ fixed arrivals the total count before
  filtering is n(16n)^(c+m+b′) times the number of ordered
  m-tuples of supported days.
* Divide each field by n(16n)^(c+m+b′)(2B)^m m! with B = 2048,
  rounding upward to units of 2^−320. A fixed arrival contributes
  its run only. For no compulsory arrival and m ≥ 1 use the
  [distinguished day calculation](Uniform2754WorkerThreeInterior.md#6-summing-blocks-without-fixing-names).
  Here the field has one fixed arrival and m−1 undated extras.
  Multiply by (p_d−c)₊/(2Bm) and the factors (p−c−i)₊
  for i = 1,…,m−1, then sum over d. Here p_d is the day
  numerator over B and p its maximum. Prove the interchange
  inequality there before symmetrizing. For a compulsory arrival
  use m extras and all m falling factors starting at i = 0.
  For neither use the zero-arrival field.

Filter by the true survivor and exit counts before grouping.
Test the required j bit. Charge unresolved slots except j and
any free slot.
Compute y from the original mask. Split by the previous-limit
test as in §4. This calculation can certify the fields directly.
There is no need to prove a radix bound for a packed integer.

### Larger counts

For c ≥ K_b or m ≥ 5, use [InteriorFold §4](Uniform2754WorkerThreeInteriorFold.md#4-a-polynomial-for-the-discarded-rank-tests)
on the exact law **before** rounding mask fields. Keep h and hence
the exit count. An unnormalized polynomial in the survivor variable
has one factor 15+z for each entering run. A day-r arrival has
factor (16−2^(r+1)) + 2^(r+1)z. For an undated extra sum these
factors over supported days. Prove the coefficient recurrence
by appending one run and splitting on survival.

In units of 1/32 let P be the largest supported site numerator,
zero for no support. Use (P−32i_b(c))₊ for each of the m extras.
Keep the slot product bounded by the product of max(1,H) at
each of the four slots, with one at j. Here H is the
undeducted charge. For each component use the larger continuation
over possible next flags, or the unique one in the last two
blocks. This costs no factor for the number of masks. Prove it by summing their disjoint exact counts.

### Arithmetic shared by the two cases

1. Check the ordinary prices on their own grids. For the grouped
   method prove the arithmetic-geometric mean bound on the d-th
   powers of the d small factors in each term. Keep the class 6
   and 7 factors unchanged. For prescribed sites verify that
   each discarded line is dominated coefficient by coefficient
   by a retained line of the same order. Check the
   four powered inequalities in [InteriorFold §1](Uniform2754WorkerThreeInteriorFold.md#1-fewer-terms-for-ordinary-sites)
   directly. A proposed root only needs to be large enough.
   Also check the D and O singleton inequalities. Use exact
   natural dot products and cross multiplication. Verify the
   suffix maxima of [`transport`](scripts/Uniform2754WorkerThreeEarlyPrices.py#L180-L214)
   cover all compatible suffixes. Check the [site prices](scripts/Uniform2754WorkerThreeInteriorPrices.py#L36-L117)
   on the 1/32 grid and the outgoing factors on the 2^−25 grid.
2. Use a common mass M = 14! · 2^416. The small fields and their
   date multipliers have denominator dividing
   2^320 · (2B) · lcm(1,…,14) · 32^14. For a large term the
   divisor before slot charges is

       16^(c+m+b′) · s_b(c) · (2B·32)^m · m!.

   There is no large term in block zero. Elsewhere c ≤ 18, m+b′ ≤ 14
   and max(c−K_b,0) ≤ 11. The binary exponent before m! is at
   most 410. In both cases multiply the numerator by s_(b+1)(h).
   Prove divisibility or check it before exact division.
3. Slot charges on the 2^−88 grid give block divisor M · 2^352.
   At the first join multiply this divisor by 2^231 for the sieve
   grid and seven turn bits. Guard and block continuations use
   units of 2^−200. Check an upper quotient z for numerator x
   and positive divisor d by x ≤ dz. Nonnegativity propagates
   such bounds through both components, including all maxima.
4. At entry multiply the E numerators at f = 0 by
   binom(q,c)(u−1)^(q−c) for c ≤ q and sum to get X. Larger
   counts have weight zero. This case costs at most

       W(k,q) · X / (u^q · 2^200) ticks.

   With W = a/b, verify aX ≤ ticks · b · u^q · 2^200.
   Derive W from the actual [pool](../../src/Alias29Pooled.lean)
   and unit cap, preserving the original q. Nothing in this
   inequality depends on knowing any other case's X.

## 6. Whole ticks for separate cases

There are 4, 5 and 6 limits on loads 4–6, 7–12 and 13–28.
Their sum over loads is 138. The two branches offer 50, 51
and 52 dates together at the respective widths. This gives
138 · (50+51+52) = 21,114 cases.

**Round each case independently.** For n cases and one spill
at a pair, the sum of their n+1 ceilings exceeds the ceiling
of the sum by at most n, by repeated use of
⌈x⌉+⌈y⌉ ≤ ⌈x+y⌉+1. So even the worst increase from the
published calculation leaves 49,852−21,114 = 28,738 ticks.
The [new replay](scripts/Uniform2754WorkerThreeInteriorParts.py)
gives the following actual targets.

| Width | Sum of case ceilings | Sum of spill ceilings | Total ticks |
|---|---:|---:|---:|
| 16 | 1,724,127,286 | 1,605,252 | 1,725,732,538 |
| 32 | 506,921,371 | 2,075,920 | 508,997,291 |
| 64 | 4,396,338 | 71,356 | 4,467,694 |
| All | 2,235,444,995 | 3,752,528 | **2,239,197,523** |

This adds 13,327 ticks and leaves **36,525** below 2,239,234,048.
Prove the sum against the new cap directly. The old grouped
total and its digest need never enter the Lean proof.

### Suggested order of work

1. Prove §§1–2 and the abstract comparison of §4 with explicit
   premises for the schedule and transition bounds. Index the
   case sum by the mathematical ranges. Require exactly one
   checked bound at every index, including zero terms.
2. Prove reusable facts once for the four rank books, guard
   counts, supported days, coverage polynomials, sieve families
   and transport lists. Separate generation from checking. A
   table entry is usable only with a proof tying it to its
   definition or to a sufficient upper inequality.
3. Prove a soundness lemma for a natural-number checker. Given
   the local comparisons and a successful evaluation, it should
   imply the case bound of §5. Recompute the positive recurrence
   or accept upper vectors for each boundary and check the local
   inequalities backwards. In the latter method share the same
   intermediate vector between adjacent blocks. Prove that a
   true Boolean check implies the rational inequality. For
   closed computations try `decide +kernel`, as in SpillRows.
4. Measure kernel work before generating all cases. Start with
   (16,4) and include (16,22,other,1,7), the largest case
   at 9,091,163 ticks, and (64,28,other,2,7), with a 256-bit
   X. These tuples use (u,q,branch,e,j). Also test j = 27,
   a last limit, and a forced day across a block boundary.
   Use unbounded naturals for products. Share proved constants
   across files. If a single reduction is too large, split by
   block and then by flag, retaining the same intermediate
   vector. Measure source size, kernel time and peak resident
   memory separately. Check the axioms of the assembled result.

### Replay

Use Python 3.11 or later with assertions enabled. From
`docs/reduction`, the first Python call checks the budget and the
second compares all 56,640 small-mask fields. The four batches
write seven integers per case, `u q triple e j X ticks`.
Here triple = 1 selects the triple branch and 0 the other branch.

```sh
p=scripts/Uniform2754WorkerThreeInteriorParts.py
python3 -IB "$p"
python3 -IB scripts/Uniform2754WorkerThreeInteriorMasks.py
d=$(mktemp -d)
python3 -IB "$p" --load 4 8 12 16 20 24 28 > "$d/0"
python3 -IB "$p" --load 5 9 13 17 21 25 > "$d/1"
python3 -IB "$p" --load 6 10 14 18 22 26 > "$d/2"
python3 -IB "$p" --load 7 11 15 19 23 27 > "$d/3"
python3 -IB "$p" --combine "$d"/[0-3]
```

The combiner checks the case keys, both inequalities for each
ceiling, the 75 original pair ceilings in aggregate and the
[original digest](Uniform2754WorkerThreeInteriorFold.md#6-replay-and-scope).
Generation uses the existing price and block routines. The
positive mask comparison shares their rank alphabet.

One run of the four Python 3.15.3 batches used 980.597 CPU seconds
in total, with a maximum per-process peak resident set of
647,053,312 bytes. The positive mask check used 8.492 CPU seconds
and 36,208,640 bytes. These measurements cover the Python arithmetic
alone. The missing work includes the physical implications in §3,
correctness of the arithmetic checker and the kernel runs.

## Checker cost

Measured 28 Dec 2026 on the arm64 build machine (Lean v4.33.1, `decide +kernel`,
CPython 3.15). These numbers decide whether §§3–5 can be checked inside the
10 h time gate. They say they cannot, on this route.

**Kernel speed.** A 200,000-step `Nat` accumulator loop takes 7.7 s
(about 38 µs per step, about 150 times CPython). `List.range 200,000`
mapped and folded takes 19.7 s and 5.2 GB (about 600 times, and memory grows
with the list). 20,000 products of 805-bit naturals take 0.8 s. Big-number
products are cheap; the per-step overhead of 25–40 µs dominates.

**Data instead of computation.** The block matrices cannot be shipped as
tables. One case calls `matrix` 73–131 times (413–685 rows, entries up to
805 bits). The 300 cases of (16,22) alone use 28,908 distinct matrices with
4.68 M entries, 475 MB as decimal text, against the 32 MiB size gate.

**Sharing.** A run of all 21,114 cases, instrumented to hash every subproblem
key (1,343 CPU s on a contended machine), found the following.

| Subproblem | Calls | Distinct over all 75 pairs |
|---|---:|---:|
| `matrix` | 2,559,900 | 1,267,377 |
| `core` (mask fields) | 2,018,803 | 256,520 |
| `tail` | 2,018,803 | 533 |
| `price` | 3,429,024 | 1,950,096 |
| `first_terms` | 126,960 | 4,781 |
| `advance` | 3,345,258 | (per case) 79,076,417 row entries |

Run as four processes of disjoint loads, the per-process distinct counts sum to
1,268,489 matrices, against 1,267,377 globally. Pairs share almost nothing:
the prices of each case enter the slot charges and arrival sites, so the
subproblems really are distinct. Python's caches already do the sharing a DP
table would, so a table keyed by (u, q, layer, state, flags) gains at most
the factor 2 of calls over distinct matrices, not 30–300. The `advance`
step alone is about 79 M row entries of 7–9 products and a maximum each. At
about 30 µs per kernel step that is about 2·10⁴ s before any matrix is built.
The whole check projects to about 10⁵ s or more.

**The older Interior route** (2,033.78 μG) has the same per-case expansion
(two `value` calls per bracket, `hi` and `lo`, with ungrouped counts). Its
note reports 6,356 + 5,488 + 5,555 + 5,593 = 22,992 CPU s of Python,
23 times this one, so it is worse to check.

**Coarser bounds (negative result).** No coarse or closed-form per-pair bound
fits. A case value behaves like price^13–15: +1% on slot fees gives
×1.04–1.05, and +1 on the first-marker rate gives ×1.14–1.26. Limits e = 1, 2
carry 88% of the mass, the branches about half each, width 64 only 4.2 μG, and
every date 5–27 matters. Rows marked "sampled" are ratios to the base on a few
pairs; the others are exact over all 75 pairs.

| Method | J (μG) or factor | Work effect |
|---|---:|---|
| Base | 2135.47 | 1.27 M distinct matrices |
| Small-mask cutoff m < 4 | 2304.11 | ~20% fewer exact fields |
| Ignore flag bit 0 (8 → 4 flags) | 2339.25 | matrices ÷1.9 |
| Both | 2522.07 | |
| Ignore flag bits 0, 1 | 4387.7 | matrices ÷3.6 |
| No flags | 11,047 | matrices ÷6.2 |
| Cutoff m < 3 | ×2.7–3.7 (sampled) | |
| Centre cutoff K = 3 from date 8 | ×2 (sampled) | none |
| Limits (1,2,3,6,q) | ×1.1–4.8 (sampled) | cases −17% |
| Limits (1,2,q) | ×10–7,800 (sampled) | |
| Single limit q | ×530–108,000 (sampled) | |
| Coarse flags on low-mass slices only | 2195.4 / 2335 / 2495 | matrices ÷3.0 / ÷3.7 / ÷4.1 |

The flag coarsening rests on Interior §5 ("a clear flag suppresses only roots
absent from that list"), which is not a written lemma. The slice selection was
a greedy knapsack. Dropping single changes is not possible: the plain term is
only 3–7% of X.

**Budget.** The low charge depends only on F + J + L (`deep_le`,
`hM1_of_balance`). So a move of F's unused cap to J that keeps the sum at
4,711.5 keeps the charge at 108096324908263/10419000000 ≈ 10374.92 < 10375.
J could rise to about 2,503.5 μG with F at 1,064.01, which is conditional on
the table and terminal proofs. No coarsening in the table both fits that
and cuts the work by 30–300 times. The saving must come from a different
probabilistic argument or a different checking architecture.

### Change of measure: J passes, matrices ×10–20

A Python test of w2's proposal: charge excess exits at their source by a
multiplicative suffix bound, with backward checks F_b(z) ≤ G_b(z) · V_b. All
numbers are exact script outputs unless marked.

| Heaviest slice (16,22,other,7), all e | Ticks | Ratio to Fold |
|---|---:|---:|
| Fold | 20,206,730 | 1 |
| w2, G_b(z) = largest state ratio F_b(z)/F_b(0) | 30,096,140 | 1.489 |
| w2, G_b(z) = (largest ratio)^θ_z, θ tuned on this slice | 20,706,250 | 1.025 |
| w2, k = x_b + z, same G | 20,795,137 | 1.029 |
| w2, excess bucketed (0,1,2,3,4,≤6,≤8,≤12,top), same G | 20,855,357 | 1.032 |

The tuned exponents are θ = 0.54, 0.54, 0.70, 0.77, 0.82 for z = 1–5,
0.88 for 6–7, 0.94 for 8–12 and 1 above. With only x = 0 allowed, the
script reproduces Fold's e = 1 numerator exactly.

Over all 3,825 (u, q, branch, j) slices, the bucketed variant with the same θ
(not re-tuned) gives a nonspill part of 2,443,939,783 ticks against Fold's
2,235,444,995 (×1.093), so J = 2,334.30 μG.

The checker is larger, not smaller. Each pair of a source excess x and a price
level k ≥ x needs its own block matrix. The full bucketed run uses 28.5 M
matrices and 907 M advance entries (not deduplicated), against Fold's 1.27 M
and 79 M. Merging large excesses into one band gave 10⁸–10²² ticks on the
heavy slice.

Interpretations that move the numbers:

* Enlargement applies to every supported site, dates below 11 included.
  Exempting those dates gives ×1.348 with the largest-ratio G.
* Before j, a slot's fee is recomputed at sites + k.
* For j < t ≤ 35, the fee is multiplied by ((q+k)/q)⁴ with α fixed.
* For dates 36–43, D, O and the complete cover are recomputed at the enlarged
  prices.
* "Today's d" is the top of the exit band.
* One G_b is shared by all states, flags and modes.

w2's own claims, the (1+k/q)⁴ growth with α fixed and fixing the schedule
before elimination, were priced but not examined.

### Knot refinement (w2): value passes, work about Fold's

On the heaviest slice (16,22,other,7), all e together, past excess only enters
through knots z ∈ {0,1,2,4,8,top}. A summand with z < x is evaluated once at
k = x and added to lower knots by suffix sums. Exact script outputs:

| Variant | Ticks | Ratio to Fold |
|---|---:|---:|
| Fold | 20,206,730 | 1 |
| Knots 0,1,2,4,8,top, tuned θ G, linear between knots | 20,912,114 | 1.0349 |
| Knots 0,1,2,3,4,6,8,12,top, same G | 20,727,782 | 1.0258 |
| Knots 0,1,2,4,8,top, largest-ratio G | 30,583,537 | 1.514 |

Work on this slice: Fold uses 546 distinct matrices and 24,957 advance
entries. The knot scheme as implemented, with one matrix per exit band,
uses 6,932 matrix evaluations and 231,446 entries. Merging the bands into one
matrix per knot, as w2 describes, is estimated (not measured) at about Fold's
count. The front check (first-coefficient table against the chord at every
intermediate integer) needed 24 lifts in 64,064 checks, the largest ×1.039.
The guard check at every x₈ raised nothing. Convexity of the block weights
between knots was not tested.

### Kernel scale, measured

One complete Fold case (16,22,other,e=1,j=7) was emitted with its block
matrices as data (1.13 MB, 2,450 entries). A Python replay of the data gives
Fold's X exactly. In Lean the recurrence is checked by `decide +kernel`; a
wrong X is rejected. The whole file takes 26.8 s wall and 1.02 GB, of which
the data alone takes 7.9 s. So the kernel spends about 19 s on 3,186 advance
entries, about 6 ms each, about 7,000 times CPython on the same replay
(2.6 ms per case). At that rate the 79 M advance entries of all 75 pairs take
about 4.7·10⁵ s, before any matrix is built.
