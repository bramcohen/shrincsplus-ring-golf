# Lower frame positions by depth and index

Keep the three statements blockStart, blockPosition and routeFrame
in SignLogRetainedHeader2752. For fixed layer l write M = maxDepth l.
First prove the general blockPosition result

    d ≤ M → 2^d ≤ j → j < 2^(d+1) →
      position l j = (w (2^d), w (M-d))

by induction on d, with a second induction on j inside the interval.
At depth zero position l 1 is computed directly for each layer. For
the next depth d+1 take n = 2^(d+1)−1. Since 2^d ≥ 1 the previous
interval contains n. Its origin doubles to w (2^(d+1)), by the word
shift and multiplication rules. This equals w (n+1), so position
takes the doubling branch. Also M−d = (M−(d+1))+1 since d+1 ≤ M.
Thus adding negative one to the old word gives the required new
level by cancellation.

Inside the interval the old origin shifted left one is w (2^(d+1)).
The tested index is strictly smaller, and 2^(d+1) ≤ 2^10 since
M ≤ 9. Both words represent their exact arguments, so the test
fails and the position is unchanged. This completes the inner
induction. Specialize to j = 2^d for blockStart. In routeFrame use
the already proved W = R / 2^j + 2^d directly. Word addition and
right cancellation suffice to subtract the origin.

The standalone blockStart finite check alone took 169 ms in the
kernel. The depth induction removes all such frame enumeration.
