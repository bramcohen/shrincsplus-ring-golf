# Ordered witness comparison at a fixed timeline

Use RetainedContact §8 and the witness idea of FirstWitness and
FirstOrders at af03faba05. We need the following weighted form. For
each trial t with endpoints a and target b, retain all names at b.x.
For each requirement not supplied at b.x choose one supplier. Let S
be the image of those choices. Its size n is at most four and may
be zero. All its elements are noncentral. Each has a displacement
among PhysicalRanks.shifts by suppliesAffects, affectsTouch,
touchSupport and loc. This choice need not minimize S.

For each n, shift vector d and ordered list g of n names, let
p(t,n,d,g) be a nonnegative charge. Require it to pay the trial's
weight when g is injective, has the stated displacements, and
together with the center covers all requirements. On a successful
trial choose a bijection Fin n → S and compose with all permutations.
The resulting lists are distinct. Each has an admissible d, which
may repeat coordinates. Summing charges over d then over lists pays
at least n! times the weight, including the one ordering for n=0.
Sum over n after division by n!. The empty and unsuccessful cases
use only nonnegativity. No independence of the trial weights is used.

At fixed n,d write F(x,c,d) for the count of successful tuples of
one target column, c centers and n additional columns at the given
shifts from x. Reindex functions into pairs by pairs of functions,
then sum over d. This gives exactly GuardPower.allCounts c n. If the
trial and list sum at each n,d is bounded by

    K * F(x,c,d) / 1020^(1+c+n) * (r/2048)^n,

exchange the finite sums and obtain K * GuardPower.total c r.
With the separate unrestricted estimate K this yields the clipped
bound. Both comparisons concern the same weighted trials. The
fixed-displacement estimate itself still requires the positional
and column arguments.
