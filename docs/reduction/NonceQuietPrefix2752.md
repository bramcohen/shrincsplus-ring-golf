# Quiet prefix costs (R.5.4.3.3.7)

The common arithmetic statement over natural numbers is

    TrackBudget.quietBound {i n m B c : Nat}
        (run : i ≤ n) (room : m+n ≤ B) : i+(m+c) ≤ B+c.

By associativity and commutativity the left side equals (m+i)+c.
Use monotonicity of m+·, then room, then add c to both sides.

For TrackWithin.prepend, quietness identifies both credits and the
slot count before and after the walk. Substitute the slot equality.
Use m = M + 40*slots s, n = N and B = B₀ + 40*slots s, taking the
room inequality from M+N ≤ B₀ by adding the slot term and exchanging
the two last summands on the left. For the tip in trackTip the same
calculation applies at B₀ = M+len. Use reflexivity for the run on
the right, whose length is exact. For prependTrack there is no slot
term, so room is reflexive on each side.

Finally if 0 < N then M < M+N ≤ B₀, giving the strict induction
inequality in TrackSmaller.walk.
