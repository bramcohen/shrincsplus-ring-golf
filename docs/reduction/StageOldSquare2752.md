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
