# CERT.3.2.6.C — old and enlarged stopping times at a join

Let xs and ys be the installed child lists at a join, both of
length at least C. Let C be the old cap on each child, and
suppose at least T accepted pairs are discovered by half-step
2C on the installed lists. The comparison uses the same
binary acceptance predicate on the old prefixes.

Apply disc_take_half at s = 2C. Both retained lengths are C,
since (2C+1)/2 = C and 2C/2 = C. Thus discovery from the two
old prefixes at any t equals discovery from the installed
lists at min(t,2C). In particular these are equal as ordered
lists at every earlier half-step.

The two old prefix lengths sum to 2C. By lt_tauH, a time
less than the old tauH is below 2C and has discovered fewer
than T pairs, so it is also less than the installed tauH.
Conversely a time less than the installed tauH has fewer
than T pairs and is below the installed length sum.
It must be below 2C by disc_prefix and the assumed number
of pairs at 2C. At such a time the old and installed
discovery lists are identical. These two inequalities on
lower sets prove equality of tauH.

The same hypotheses identify emitHalfStep for the lazy
discovery convention, whose endpoint is stopStep rather
than the full length sum. For the old prefixes stopStep
is 2C. For the installed lists it is at least 2C by
two_mul_le_stopStep. By disc_prefix, both stopSteps have
enough pairs. Therefore le_disc_emitHalfStep gives enough
pairs at each emitted stopping time, and
disc_lt_of_lt_emitHalfStep gives too few at every earlier
time. The old stopping time is at most 2C and its list
agrees with the installed list there, which bounds the
installed stopping time above by the old one. At that
installed stopping time the lists again agree, giving the
reverse inequality.

Apply this comparison at each reached join only on outcomes
whose old projection supplies enough pairs there. The old
square may fail to contain T pairs while a later installed
half-step does contain T pairs. For example C = 1, xs =
[0,1], ys = [1,0], equality as predicate and T = 1 give
no match in the old square and a match after drawing the
second left item. The hypothesis cannot be removed.

## Lift the old-square comparison through the priced HT tree

At a widened join, restrict its child tape to the earlier
ranks of each of its two sides. The lists from Salt.left
and Salt.right on that restriction are the corresponding
widened lists truncated to the old width: evaluate each
list at an index below the old width and use Fin.castLE to
read the same tape value. In particular their match predicate
uses the same residue values at every retained rank.

Define the restriction of a widened ResTree recursively.
At a leaf the tree value is unit. At a join take the
two-side tape restriction just described and restrict each
child subtree. The modulus is unchanged at every node.

Use the following old-demand invariant on an old shape,
its restricted residue tree, and the demanded output count T.
At a leaf require T within its old cap. At a join require
T within the old output cap and T matches in its old square.
If s is its old reach, require the same invariant for the
left demand (s+1)/2 and right demand s/2. This is a
predicate on the old projected data and the demand, with
no test of future installed draws.

On this invariant, WShape wt of the widened tree equals
WShape wt of the old restricted tree. Induct on the old
shape, generalizing the widened residue tree and T. At a
leaf both costs are (wt−1)T. At a join the old-square
comparison makes both replays stop at the same reach s.
Their child demands therefore agree. The two induction
hypotheses identify the child costs, and adding the same
local s finishes the equality. A root offer count added
to this cost can be kept fixed up to the old offer horizon.

This comparison is for the ideal logical traversal. The
installed simulation needs to identify those same logical
prefixes and to account for callback or terminal blocks
separately. On any good-success outcome the old-demand
invariant must be established before replacing the enlarged
cost by the old price integrand.
