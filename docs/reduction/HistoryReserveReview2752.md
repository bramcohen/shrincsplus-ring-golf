# First-date reserve and varying helper owners

## InteriorHistory §9 at bfffc85119

Verified. In natural units, each positive denominator gives
Nₛ/dₛ ≤ tₛH/65535. Sum at fixed candidate and coordinate. Factoring
255 from 65790 and 65535 gives 258/257. The numerator of the difference
from 257/256 over the common denominator 256·257 is 257²−256·258 = 1.
Consequently 65792 R ≤ H is sufficient, including H = 0 where each
Nₛ and R vanish. For R = 105 the threshold is 6908160. At one less,
the two shards in §9 have individual shares within 16 bits and meet
both local bounds with equality. Their sum plus 105 exceeds the cap
by exactly 1/65792. This only asserts sharpness given the inequalities.

Apply the bound to each candidate after its shard sum. A common
upper bound then survives the maximum. A separate maximum on each
shard could add incompatible candidates. For a released mode i+1
the coefficient on age z is zero for z < i and 2^(6−i)/128 otherwise.
The unchanged and compulsory terms also have nonnegative coefficients.
Distribute over each finite sum before applying mode_bound. The
reserve is part of this initial comparison, so subsequent linear
operations carry the same multiplier. This argument still needs the
actual numerical share and reserve inequalities at each coordinate.

## InteriorHistory §10 at ee00057863

Verified under the pointwise covers. The stronger statement needed
for variable owners has the following signature in mathematical form.
Take fixed disjoint intervals D, U = readsLast D, and V = visible U.
For each i take wᵢ : GuardData → Bits (D.len i) → ℚ. Define

    W(r,b) = C(V r) ∏ᵢ wᵢ(V r, restrictionᵢ b).

If rest(o) ≤ W(r,b) for all o,d with (b,r) = augmented U (o,d),
then

    avg rest ≤ avgᵣ (C(V r) ∏ᵢ avg (wᵢ(V r, ·))).

To obtain the premise from the original words, apply visible_eq
also inside each wᵢ, then fixed_read for each bit. Adjoin d, transport
the uniform mean by augmented, commute the two finite sums and apply
D.factors at fixed r. This proves the conclusion. At this revision
original_cover and positive_product in HistoryProduct both take
w independent of r, so they require extension for this application.

Now split r into the owner tuple x and all other coordinates y by
pointwise projection and pairing. A pointwise upper bound K(y)∏ₗhₗ(xₗ)
has mean (avg K)∏ₗ avg hₗ by independent finite sums. Keep the target
owner test in K and fix its value externally in the hₗ. For u possible
owners and target a, multiplying each mean by u gives 1 for [x=a]
and the sum of F(x) over x≠a for [x≠a]F(x). For the fresh endpoint
that sum is

    (u−1) avg_{(x,word) ∈ offOwners(a) × Bits n} [endpoint(x,n,word)=y₀].

This is the mean bounded with factor 2048 in owner_cost. At n=0 the
word space is a singleton, so the formula still tests the actual
owner. An unused noncenter pays u−1. The same owner must be retained
for all intervals on one label. For example, with two equiprobable
owners two copies of [x=0] have joint mean 1/2, exceeding 1/4 from
independent resampling. The record argument is needed to isolate one
fresh interval per noncenter.
