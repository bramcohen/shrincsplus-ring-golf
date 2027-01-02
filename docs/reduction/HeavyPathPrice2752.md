# Scalar price of one physical timeline

For [HeavyPhysicalPath](HeavyPhysicalPath2752.md) it suffices to
estimate label sequences realized on a retained draw. Require the
guard prices to be nonnegative. Each labelled action is nonnegative
on both components, so induction on the fold gives nonnegative path
price for every sequence, including inconsistent ones. A sequence
with no realization has zero probability. Use that fact to restrict
the local obligation before forming the exact bill.

For a realized path let s(z) be the boundary state, x(z) the plain
price and y(z) the changed price (including the normal term at the
head). The action has its sole possible nonzero entry at s(z),s(z+1).
Define a scalar fold from a pair (v,w) by

    (v,w) ↦ (v x(z), w x(z) + v y(z)).

On arbitrary incoming vectors the new vectors are concentrated at
s(z+1), with values given by this scalar fold applied to the previous
values at s(z). This follows by collapsing the state sum to s(z).
For a list of n compatible actions starting at s(0), induct on n
with terminal vector (g,0), evaluating on a pair of vectors already
concentrated at the initial state. The empty product gives w g(s(0)).
For the eleven-block path handle the first action separately to
allow the full initial distribution. Thus the bill for one branch
is precisely g(s(11)) times the changed scalar output starting from
(initial(s(0)),0). The three-bit terminal test is the top bit of s(11).
This requires no factor for the number of flag strings or state
strings. Those have already been fixed by the draw.
