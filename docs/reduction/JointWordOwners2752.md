# Discharging the pointwise owner product (6.2.2.10)

Let D be the disjoint intervals of JointIntervals. On interval i
use a zero-one test W i x on words, where x is the initial owner
of label D.label i. Parameters fixed by the record may be read
freely. Define f l x to be the product of the averages of W i x
over all intervals of label l, with empty product one. In
particular the first endpoint may depend on x. A prescribed word
has average 2^(-length), and a fixed endpoint has the average
from avg_endpoint. An endpoint starting from a later known site
ignores x.

Take C to be a times the indicator of the target core R and of
the initial pattern, expressed as a product of indicators E l x
that (x=R.owner) iff l belongs to I. Since visible preserves the
owners and target, afterWords is exactly

    (∏ l, f l x_l * E l x_l) * coreTest R a.

For the first product, group by D.label using the fibres over the
universe. For l in I the factor is f l R.owner times ownerTest,
and for the others it is ownerTest directly. Consequently the
constant in coreTest becomes a * ∏ l in I, f l R.owner. This
handles nontrivial runs of initial centers as well. It needs no
choice of a first interval for an unused label.

For OriginalCover use as rest a times the indicator of the
conjunction of the target, initial and interval tests evaluated
on the original 45 turns. The product equals this indicator
exactly by the all-true case and a zero factor otherwise. Thus
the only remaining support step is that the record implies
these particular word tests and the selected vector tests.
