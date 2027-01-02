# One combined integer payment for a tail cell (6.2.2.13)

Fix a valid tail cell c,m,h and f = forced M, where the mask and
tail specifications agree on the force and support. Set

    d = tailDiv K T c m f,  R = (radix b)^(c+m+f+1),
    v = tailPoly M c m,     H = K.ratio^(h ∸ T.l),
    W = K.mass / d * v.getD h 0 * H.

Here W is the coefficient paired with m in the emitted tail row,
using the true exit h. Let p be the worst remaining site numerator
at the folded entrance and cap the slot cap. Let x and y be the
unnormalized physical sums on the two disjoint sides at h, with

    x+y ≤ mass (counts h X) 0 0 * cap * p^m,

where X is the full rank observation list in JointTailLaw. Then

    (x+y) * K.mass * H ≤ cap * (W*p^m) * (R*d).

By tailLaw the right side of the hypothesis is R times the survivor
coefficient times cap times p^m. Multiply by K.mass and H. In the
result substitute K.mass = (K.mass/d)*d by tailDivides. Reorder
the natural factors. The inequality is exact even when p or cap
is zero. If no row is emitted for a zero coefficient, x+y must
itself be zero. The displayed comparison is before the final division
by the positive common denominator and retains the shared total.

For the hypothesis it suffices to use a list of observations of
degree h with a Boolean side and any per-observation price at most
cap*p^m. If an observation is suppressed give it price zero. By
induction, at each head only one side increases and the increment
is at most the observation weight times the bound if degree h and
zero otherwise. No comparison of maxima for independent sides is
valid in place of this combined estimate.
