# Rendering large row vectors at 2,752

Keep only k, x, the tag on x, the remaining y count and its normalized
tag, the total arrival count n, and the two flags. Replace y by
min(y,q-x-(k+n)) and clear its tag when the result is zero. Applying
the same truncation again changes nothing, so groupAt agrees on every
early count e. There are four count fields, two tag fields and two
Boolean flags. The sorting index therefore uses 26 bits on valid rows.

Test entries through n. If all are at most 2^590 use emitRow. If they
are all below 2^1180 use emitSplit. The load-12 trial had a largest
entry of 286 bits, well within the first test. No estimate is required
for correctness. In the remaining case sum the output of the unit
vectors at e, scaled by the full natural entries outside the packed
words. Each unit vector meets the first bound. Its row price equals
the e-th group price by the single surviving summand.

Rows with k+x+n above q are empty and are assigned zero value.
These cases give the vector equality needed for the bundle identity
without hypotheses on the accumulated mass.
