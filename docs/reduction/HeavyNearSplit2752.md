# One column per tag and near alternative

Fix the parameters of Owners.BySet including x and S. Use the entire
liveSet, with the positive prices of HeavyMarkerTerms. Give every index
its tag from its large list. For a positive tag m+1 take the unique name
from HeavyNearSource. Filter the indices into the following sets.

* Normal with tag zero, paid by mass 0.
* Normal with tag m+1, all m+1 reflected bits zero and the named
  helper not joining. Pay half of mass (m+1).
* Forced at (z,b) with tag m+1, the same zeros, the helper joining
  and time z b = j+m+1. Pay half of mass (m+1).
* Free at (z,b) with tag m+1 and first one at i < m+1 with
  time z b = j+i+1. Pay the whole mass (m+1).

Here mass includes the front denominator. Multiply each rate by the
common guard factor. Set both rate and set to zero when the test on
the target or the date fails. There is only one column obligation per
set and history, summed over all marker choices and all orderings.
In particular, neither the name nor the large route indexes the rate.

Use positivity to bound the whole sum by the sums over the sets.
Indeed near_limit gives tag zero or m+1 for m < 6. In the latter case
either all bits vanish or split_one gives an i with firstOne. All
requested dates are below 44 so the quotient and remainder by four
give the block and turn. In the zero case the two possibilities for
joins exhaust the named helper. No union bound on names is needed.

For a nonempty set use normal_reference or forced_ref for each term.
The latter yields the compulsory count inequality from any member.
For empty sets use the empty row type with a nonnegative rate, even
when a compulsory count is infeasible. GroupBound therefore follows
from the corresponding ColumnBound. Sum the bounds via Groups.cover
using Option (Fin 6) for normal, Fin 6 for forced and pairs (m,i)
with i in range (m+1) for free. The three cap sums are exactly baseAt,
forceAt and freeAt times the common factor by distributivity. This is
Target.Split for the restricted bill, hence Owners.by_set supplies the
cost comparison once the physical column inequalities are available.
