# Checking pooled bounds by consecutive products (W19.79)

At cae8a714ff, retain Alias29Pooled.compatible and all nine witnesses.
Change only how each conforms subgoal is discharged. Set Q = 2^40 * 1000000.
For fixed row w, scale a and k < 3 write b = n w * tickets k.
At index i start with the following invariant for y = 0,1.

    N_y = b^i * e w k y
    D_y = i! * (denom y)^i

Initialize with the weights and two ones. At each step put j = i+1,
multiply both N by b and each D by j * denom y. This preserves the
invariant at j by pow_succ and factorial_succ with associativity and
commutativity. Set R = pooled k j * a * (if i < 28 then 1000 else a)
and T = R / Q in naturals. Check N_y ≤ T * D_y for both updated pairs.

For D > 0 the exact comparison lemma is

    theorem fits (N D R : ℕ) (h : 0 < D) :
        cdv N D * (2^40 * 1000000) ≤ R ↔
          N ≤ R / (2^40 * 1000000) * D

First move Q across by natural floor division. Writing N = uD+r
with r < D, cdv equals u if r = 0 and u+1 otherwise. In the first
case cancel D. In the second case uD+r ≤ TD holds exactly when
u < T since uD < uD+r < (u+1)D. This proves both directions.
Both denominators stay positive by their concrete positive bases.
The two comparisons together are equivalent to max of the two ceilings
being ≤ T, hence to the original upper inequality.

Define scan w a k i N0 D0 N1 D1 len by structural recursion on len.
Return true at zero, otherwise take the step above and conjoin both
tests with scan at j on the updated pairs for the predecessor length.
Under the invariant, scan = true iff the conforms inequality for this
k holds at each index i+h with h < len. Induct on len generalizing
the state and i. At successor split h into zero (comparison lemma)
and successor (induction hypothesis with updated invariant and
i+(h+1) = (i+1)+h). This also proves a failed comparison can stop
immediately. Instantiate at zero for 98 steps and check three k values.
Regroup products to match the original left-associated expressions.

scripts/ReaderPooledScan2752.py compares 5,292 states to direct powers
and factorials. All passed at the supplied budgets and at exact equality,
and all failed one unit below equality. Per 2,646 steps this replaces
two large ceiling divisions by one small floor division and two products.
The recursion also avoids explicit repeated powers and factorials.
Kernel reduction may already share terms. Reserve 5,000 source bytes
for the proof and scanner and credit zero seconds until a queued paired
test shows savings after replay. No μG change. Use only if this family
survives. Measure separately from W19.78 with the same bank on both sides.
