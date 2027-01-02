# Tail occurrences and normalized prices (6.2.2.13)

For mask M and tail T with matching support and force, expand
tail K T in order as flatMap over c below min (T.before+1) 29,
then m below (if M.support ≠ 0 then 15-forced M else 1).
Use tailCell K T (forced M) c m (tailPoly M c m). This follows
from tailRows by rewriting T.support and T.force. At an eligible
cell (T.k ≤ c or K.small ≤ m) expand the cell as filterMap over
h in range (min (T.after+1) v.length), v = tailPoly M c m.
Indeed zipIdx after truncation equals the list of these indices
mapped to (v.getD h 0,h), by lengths and pointwise lookup.

Keep exactly nonzero entries with d = c+m+forced M-h ≤ T.hi.
The emitted key is min c T.k, min h T.l, and the bit for
T.lo = 0 or T.lo < d. Its term list is [(m,W)] of
JointTailPayment. This equality of lists retains multiplicities
even when several cells have equal keys. Zero coefficient at h
implies both sums vanish by bothSides and tailLaw.

For a kept occurrence write D = R * tailDiv K T c m (forced M)
using R from JointTailPayment. With D and den positive the
physical pair has coordinates x*K.mass*H/(D*den) and
y*K.mass*H/(D*den) in the rationals. Add over the common
denominator, multiply through by positive D*den, and apply
tailPayment with cap = matrixCap A and
p = A.sites.foldl max 0 - mk.u * min c T.k. The singleton
tailEval is W*p^m by one fold step. Both coordinates are
nonnegative, so tailPiece gives Fits at every output key.
This step still needs the physical identification of x,y.
