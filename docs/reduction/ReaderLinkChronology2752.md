# Chronological cover for R.13.7

Fix the entire exterior and both halves before the suffix tape. Work
on Words N. At i let ask i t be the optional address of an eligible
first free read. Require that changing word j for i ≤ j leaves this
value fixed and that two occurrences of the same present address have
equal indices. Take the site-specific optional prescribed response,
a partial successor function next of address and response, and a
function recover of two addresses recovering the entire response
whenever next has that successor. Terminal target sets for double
and triple families depend on the query and have cardinality at most
2^256 times h2_2752 and h3_2752 respectively. No distributional
assumption about the sequence of addresses is needed.

First prove a ReadAfter constructor. For an event covered by some
index where a gate holds and the word belongs to a target set, it
suffices that the gate and target at that index are unchanged by
varying that word, the gate implies the prior, holds at most once
and bounds the target cardinality. Use the gate and membership as
the hit predicate. A fixed index and a predictable singleton specialize
this to floorQ squared.

Define Link u v by present addresses at u and v with next of the
former and word u equal to the latter. A backward Link u v, v < u,
costs one full word at u by recover applied to those two addresses.
Read a terminal at v by testing the appropriate set on word v.
This event is fixed under changes at u. Thus a terminal at v and
Link u v satisfy InOrder, terminal first. A prescribed hit at i
costs one word with trivial prior.

For three stages with first indices a,b,c in stage order, assume
the indices are distinct, both links and the terminal at c hold,
and the order is not increasing. If c < b forget a and use the
previous backward estimate at c,b. Otherwise b < c and b < a.
Fix v = b and u = a. The address sought after v is next of its
query and answer. The gate at j requires j > v and the first read
there of that present address. This gate occurs at most once. Its
truth is unchanged by varying j since v < j. Restrict it either
to v < j < u or to j > u. In the first interval read the terminal
first. The resulting existential event is invariant under changing
u because each witness j is earlier. Then charge the backward
Link u v at u. In the second interval read Link u v first. Add it
to the later terminal gate since u < j makes it independent of
word j. Thus both intervals satisfy InOrder without a sum over
the third index.

Use the three triple cases in that order and the double backward
case as Path events. Their union and the prescribed hits cover
every inversion described above. Intersect the exceptional event
with usability, without restricting the tape space in any count.
Path.nonterm_bound, Path.pair_bound and linkPopulation then give
the five cover and count fields and aggregate estimate. Application
to a particular machine requires identifying its first free
queries, targets and links with these functions.
