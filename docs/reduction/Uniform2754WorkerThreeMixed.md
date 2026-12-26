# A target-dependent price for a padded block

**Paper lemma for the right side of [item 4](CandidateObligations.md).**
It bounds the free experiment after projection. The comparison from a
pinned history to that experiment remains a physical obligation.

## Statement

Fix width index k, block b and a nonnegative function v on 0,…,16
increasing in its index. Take any finite collection of terms. Each has
a fixed nonnegative coefficient λ, a population cap q, a marker count m,
a phase p (none or a forbidden day), and a
[slot history](../../src/Uniform2754HighSourceOrderedEventOrdWindowSlots.lean)
s with entry index c. Write n for its free population. We can choose
separate histories for separate terms. The choice precedes the fresh
word draw.

For a mark a write I for its paid mask and g for its exit increment.
The plan P has phase p, capacity q, continuation v and miss fees f in
[0,1]. Allow arbitrary nonnegative weights ρ(w,a) on the full
[target key](../../src/Uniform2754HighSourceOrderedEventOrdTargetAverage.lean)
w. No normalization is required. With U a fresh target word and
W(x) = targetKey b (readWord b x), set

    L = E[ Σ_a ρ(W(x),a) P(a).pay(outcomes k x (4b) y)
           | (x,y) in jointCell k b s.z ].

Define B(w,a) using [bookPay](../../src/Uniform2754HighSourceOrderedEventOrdWinBook.lean)
at this key with the following arguments. A paid forbidden day gives
B = 0 before applying the table.

| Row | Book phase | Centers | Away | Outside factor |
|---|---|---:|---:|---:|
| c < 16, ordinary | none | c | q − max(c,m) | 1 |
| c < 16, p = d | d | c | q − m − c | (2046/2045)^(nd) |
| c = 16 | none | q | 0 | 1 |

Use natural subtraction. At the front take f(d) = 1 to charge the
required miss. Keep this value when dropping the phase at overflow.
B includes the outside factor. Then

    Σ_l λ_l L_l ≤ Σ_l λ_l E_U[ Σ_a ρ_l(targetKey b U,a) B_l(targetKey b U,a) ].    (1)

The same result holds for the sum of an ordinary term and one term
per eligible warm day h. Multiply the latter by its nonnegative warm
fee, set the paid bit h and replace g by g+2 before clipping. Use only
days h outside I and different from d if there is a forbidden day.
For masks depending on a, put the eligibility indicator in ρ. A shift
beyond the range of `Mark` can go directly in `Plan.extra`, a natural
number. There is no product of two warm fees here.

## Proof

Fix a term. Let K be `targetPast k b s.z.1` and take the list X of
`historyHelper` for the n slot labels. The event K fixes the path and
earlier digits. The helper filters in `jointCell` use the reference
target. By [weight_pair](../../src/Uniform2754HighSourceOrderedEventOrdLinkProduct.lean)
and [iid_vector and iid_const](../../src/Uniform2754HighSourceOrderedEventOrdLinkVector.lean),
the joint probability is Pr(K) times H, the product of the n filter
probabilities. The inner unnormalized helper sum for a fixed x and
mark is `iidValue` on X. [history_ready](../../src/Uniform2754HighSourceOrderedEventOrdLinkClass.lean)
and [past_all](../../src/Uniform2754HighSourceOrderedEventOrdSliceReady.lean)
give `readyFree` for each x in K.

**Bound that sum by H B(W(x),a) before averaging x.** If the mask
pays the forbidden day, [frontGroup](../../src/Uniform2754HighSourceOrderedEventOrdMultiSlices.lean)
is identically zero. Otherwise use these cases.

* Below 16 the actual center count is c. For ordinary rows
  [book_bound](../../src/Uniform2754HighSourceOrderedEventOrdSortBound.lean)
  first gives n−c away slots. Insert away rows up to q−max(c,m)
  using `s.away`. For a pointwise proof use
  [ordinary_group](../../src/Uniform2754HighSourceOrderedEventOrdWindowMonotone.lean)
  at x and [extend_table](../../src/Uniform2754HighSourceOrderedEventOrdWindowExtend.lean)
  on the appended normalized rows. This is the inside of
  `away_increasing`, before its average.
* At a forbidden day below 16 use `book_front_bound` with
  `s.front` giving n = q−m. The off-center reference puts its day-d
  resolve mass in neither outcome, as in
  [frontRow](../../src/Uniform2754HighSourceOrderedEventOrdFrontRow.lean).
  Its comparison costs 2046/2045 per free label per earlier day.
  No helper is added. A physical hit at d still kills the term.
* At overflow use [book_overflow or book_overflow_front](../../src/Uniform2754HighSourceOrderedEventOrdSortOverflow.lean)
  with `s.size`. Drop the forbidden test before promoting and
  extending in the ordinary book. Neither the old phase nor its
  factor remains. These two lemmas only require n ≤ q for the size
  comparison. They also justify an explicitly chosen all-centered
  upper row for a residual population with fewer than 16 centers.

At this fixed target multiply by ρ(W(x),a) and sum over marks.
Apply `target_le` with scalar H and function
`w ↦ Σ_a ρ(w,a) B(w,a)`, using
[past_stable](../../src/Uniform2754HighSourceOrderedEventOrdSlicePast.lean).
The denominator Pr(K)H is positive by `s.positive`. Cancel it and
sum with the λ weights. This proves (1).

In particular, an upper bound u(c) for the right side of (1) can
replace the last comparison in [Replay.middle](../../src/Uniform2754HighSourceOrderedEventOrdWindowModel.lean).
The original `MarkerStep` with constant masses need not express these
terms. For instance, take one centered helper, one required day,
zero miss fee, constant continuation one and two equally likely
ranks. At the two target ranks its hit chances are 1 and 3/4. Taking
ρ to select the low target gives 1/2, while multiplying the two
averages gives only 7/16.

## Applying the row

The entry inequality must use the same free history and preserve
the pending tests needed to apply v. It may use a finer partition
than the slot history. On each exit piece E first prove
`weight E G_next ≤ Pr(E) v(index(E))` under the actual conditional law.
Any nonnegative weight still multiplying the continuation must be
constant there, or included in that inequality. Summing after this
step is valid even for overlapping positive witness contributions.
An unweighted estimate on the union of the pieces does not suffice.

For a prescribed front miss, storing a dummy zero fee that is replaced
by one only while the phase is present changes the overflow row.
With the phase gone that zero would require a hit. For example, with
constant tail one, no other requirement and all q helpers centered,
there is positive probability that all stay and lose on day zero at
a target above the minimum. The ordinary row requiring a hit costs
strictly less than the row that forgets the test. Use fee one at d in
both the ordinary and single-warm calls, including the overflow branch.
This conclusion is independent of whether the rounded final total
changes.
