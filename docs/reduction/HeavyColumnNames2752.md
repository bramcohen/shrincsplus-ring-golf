# Aggregating ordered lists with a variable target site

Fix a load q, terminal center count c and nonnegative price K on
one timeline. Include the target among the tickets using Unit ⊕ L.
Write C(v) for the labels at the target site at date 44 in draw v.
Require |C(v)|=c only on positive guarded trials.

For each n choose a finite set of injections e from Fin c ⊕ Fin n
into L. It suffices to have one for every size-c subset C and
ordered injection g of n distinct names outside C, with left image
C and right list g. Such a set exists by choosing one enumeration
per C and appending g. Thus the left order can be fixed without
a factorial charge. Distinct ordered right lists cannot choose
the same e.

Use the position and rank price G(e,d) of HeavyColumnExchange for
each e and displacement list d. Require invariance under changes
of tested head bits, nonnegativity, and coverage of the trial price
for every positive guarded trial with left image C(v) and right
list useful at d. A useful right list is disjoint from C(v) since
all six shifts are nonzero. Consequently all tested sites align
with the actual target site x. The useful predicate supplies each
of the four bits via a center or a right name. This is the tested
guard. By HeavyGuardPower.guard_iff, the tested indicator on the
column vector is unchanged when x is replaced by zero. In particular
one may average at zero even if x varies with the draw.

For each successful draw and ordered g use as its charge the sum
of G times the zero-site indicator over e with right list g.
There is at least one paying summand for every useful g. This also
pays the nonpositive cases. Summing over all g removes the right
list test exactly once per e. On unsuccessful draws use zero as
the trial price in the ordered-witness comparison. Exchange finite
sums with the average and apply the column factorization. If for
each n,d the sum of tape averages over e is at most K(r/2048)^n,
the result at n,d is at most fixedRate at zero. Summing over d,n
and dividing by the ordering factorial gives K times total. The
unrestricted estimate then gives K times clip. This argument permits
signed trial weights, while the position prices must be nonnegative.
