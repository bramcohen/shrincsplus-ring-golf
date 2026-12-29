# Restricting the final incoming pair before the rank read

## Approach and estimate

In the final price the lastWeight guard discards most of the square
of incoming pairs. The uniform part of RetainSlotFloor2752 removes
another edge of this domain even before reading the incoming digit.
Count one copy of each pair (k,x) with k+x ≤ q, independent of the
remaining tags and counts. The script RetainFinalTriangle2752.py in
scripts counts 1372 positions at load six. The weight guard leaves
210 and the degree guard leaves 140. At load 28 the square count is
365835 and the weight guard leaves 35960. This concerns the number
of iterations, including zero-weight positions.

## Proof

Let A be 2 at loads six and seven, 1 at loads eight through nineteen
and zero otherwise. Fix a state and write K = k + max(x,A). The
index j in the square is E+(q+1)L with E and L both at most q.
Outside K+E+L ≤ q there are two cases.

* If k+x+E+L > q, lastWeight is zero.
* Otherwise k+A+E+L > q. This requires A positive, so the load lies
  between six and nineteen. Set b = q−(k+E+L). Then b < A and
  q−b ≥ 5. Every due word population r is at most four by its four
  summands, each a Boolean converted to a natural. In particular
  r ≤ min(4,q−b). Hence the degree cutoff used by the shortened lane
  is at least A and the lane returns zero immediately. Both mask
  branches give zero even before a price or a weight is evaluated.
  Summing over masks, s and the four directions preserves zero.

The entire sum is therefore zero when K > q. Otherwise let n = q−K.
Take L from zero through n and E from zero through n−L, reading the
same j and using the same payment inside the sum. Indeed the original
square splits into q+1 consecutive blocks of q+1 entries by induction
on the block count. For each block the discarded suffix is zero by
the two cases above. Every discarded whole block is also zero.
Induction on the removed length proves both truncations for natural
sums. The retained count is (n+1)(n+2)/2 by adding the lengths.
Both direct and propagated prices admit this substitution since the
proof treats the start flag and incoming bit as parameters. Rewriting
both prices leaves the full score and the target inequality unchanged.

## Kernel design

Use parametric equalities of natural sums. Factor the proof that the
removed rows vanish from the arithmetic of indexing, so no mass, rank
entry, tariff or packed word needs reduction. Do not evaluate a
transposed table to establish the reindexing.
