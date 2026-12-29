# A common transition after unpacking

For the forward certificate in RetainForward2752, split an entry with
n arrivals by e early and n−e late arrivals. The ordinary and young
encodings both have the 590-bit bound in LightCap and LightVector.
Thus vectorCostEq gives an equality with slicedCost before any
weights from different starting states are added.

For fixed q,u,b store a key with k, x, tx, n, e, the two input bits
and the pair

    r = min(y, q−x−(k+n)),   t = if r = 0 then 0 else ty.

Its outgoing state at survivor count s and tag a is
(s,k+n−s,x,r,a,tx,t), with a reset to zero at s = k+n.
The original z and tz occur only in the incoming coefficient.
The rank depends on k,e,n−e and the bits. Both scale powers
depend only on the key. Expand slicedBill and commute the e sum
through s, the outgoing bit and the tag. What remains is the price
of this key times the extracted incoming coefficient. This proves
that the grouping leaves the exact charge unchanged for an arbitrary
continuation.

In particular each key can receive a sum of masses times incoming
coefficients, even if that sum exceeds 590 bits. No grouped sum is
read as a digit in the original vector word. At load 6 the trial
forward sweep needed at most 4349 nonzero groups per step per width.
This counts the corrected gate at scale 2^192. The group count
is a scheduling estimate only.
