# First mixture with missing upper alternatives (6.2.2.13)

Let ds : List Change be the offered alternatives, W : Nat → ℚ
the physical coefficients, and v : Nat → X → ℚ the common
continuation bound for each code. Assume v d y is nonnegative,
W d ≤ sieveRate q menu n d, and each d below 13 with W d ≠ 0
occurs in ds.map Prod.fst. Then

    (∑ d ∈ Finset.range 13, v d y * W d) ≤
      mixture ds (sieveRate q menu n) (fun dv => v dv.1) y.

First discard zero W terms by filtering the finite sum. Only on
that filter enlarge W to the sieve rate. The filter is contained
in the set of offered codes. Extend the sum by nonnegativity of
the sieve rate and continuation. Finally the sum over the set of
offered codes is at most the sum over their list with multiplicity:
induct on the list, adding a new code on both sides if fresh,
otherwise increasing only the right side. The latter sum is the
actual mixture by map composition. Multiply by the nonnegative
scale to apply this at Dispatch.

The order is essential. Replacing W before discarding zero terms
would require a false converse of support, as in JointMixAudit.
