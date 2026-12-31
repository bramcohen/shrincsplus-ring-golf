# Share direct rear actions across front counts

This is a neutral rearrangement of the [factored](DirectFactorFees2752.md)
terminal in the [folded model](DirectFoldCost2752.md). It leaves
the fee approximation and terminal clipping obligations unchanged.
No change to the original numerical price is inferred from those
approximations.

## One cache per q,j,b,w

Fix q,j,b,w. Write h=j+b and sweep K from j to q−b−w,
setting a=K−j. For s≤a and ticket version H, store

    V(s,H,fine) = ∑ᵥ B′(v,w,s,H) ⋆ Dᵥ(h,b)

using the reversed action in DirectCapPrice. Use common precision
and clipping within q. In the fine case v includes zero. For coarse
use just the nonempty maximum acting on the sum of the nonempty
columns and handle the empty case as before. The rear book in
prepare depends on q,H, with the fine key determined by v,h.
In terminal the D column depends only on q,h,b and that lane.
Thus this cache key needs neither K nor d. In particular changing
a changes the falling factorial and power outside the cache.
Keep the fine/coarse bit even at equal h. Use threshold 5 for
the reference, or 6 only in the separate fine experiment.

For d=0 through q−K−b−w, front orders run from 0 through w.
If w+s>12 only the high version can occur. Otherwise low occurs
at d=r=0 and high is possible exactly if q−K−b>12, attained
at maximal d and r=w. Hence these tests give the union of the
requests over d. Compute the corresponding scaled action with
a↓s and 4^(a−s)(8+4X)^(a−s) once for each used version at
this K. Keep high on the two sides of w+s=12 in separate sums.
Every actual term reads its own version and scale. Induction on
the sweep maintains the invariant that every filled key contains
the displayed sum, since insertion depends only on that key and
the four fixed indices. Discard the cache after this sweep.

## Four high front products

At fixed K,j,b,w,d and high region, the fine front book in
prepare takes the coefficientwise maximum within each popcount.
Consequently A′ is identical within a class even after restricting
orders and rounding. For t=1,…,4 replace

    ∑_{M with popcount t} U*_M A′_M
      by (∑_{M with popcount t} U*_M) A′_t.

Sum **already rounded** U weights. This is distributivity,
including after folding. It preserves the sum over all 15 masks
and the nonnegative partial sums are bounded by the same total.
Retain the existing carry obligations for individual packed
operands. Low front products, the fee bias and coarse empty
rear are unchanged.

## Cost

Run `python3 -I -B docs/reduction/scripts/DirectRearShare2752.py`.
Output SHA256
`18d4d7bf7676e1d1caff519f863a6e34fe2200e4a40e1d619dc335af8745b882`.

For threshold 5, rear applications go from 4267846 through
2641332 used to 770890 after sharing. Scale products drop from
2689696 to 1507647. There are 100016 high fine regions saving
11 products each. At most 202 individual lane applications
populate one cache. Keeping just the aggregate per key is enough.
The total reduction is 5779181 products per pass. For threshold
6 everywhere it is 6611740 against that variant's own baseline.

G4.1 neutral, 0 μG relative to the same factored folded evaluation,
+22000 B proof allowance, −427.659394 s for threshold 5 in the
two-pass 37 μs model, medium risk. D affects prefix products
only and is disjoint. Do not subtract from a model already
excluding unused versions or already grouping high fronts.
Counts omit cache plumbing, additions, terminal setup and proofs.
The price and checker gates still require independent validation.
