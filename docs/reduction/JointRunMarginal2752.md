# Unrestricted survivor counts (6.2.2.13)

For an actual target a of block b and r ≤ 4,

    pairAt (rankToken b a r) 0 =
      ((16 - 2^r) * radix b, 2^r * radix b).

At requirement zero the hit indicator is one on every unresolved
mask. Thus both coordinates ignore the mask and depend only on the
degree. For fixed helper index y the degree is the indicator that
the turn discrepancy word vanishes from r to 3. Exactly the prefix
of length r is arbitrary. Verify the two counts on the sixteen
discrepancy words for each of five starts, independently of y, a
and b. Sum over the helper list by induction. This establishes
(15,1) at entry, (16−2·2^j,2·2^j) at a day-j arrival, after removing
the radix. No independent rank choice may be charged a second time.

The symbolic counts are used in the tail even though the real
unresolved masks are correlated. The constraint on the two side
classes combined only uses the unrestricted survivor count.
