# Reducing row 7 to a set with no further fitting key

## Approach and estimate

Continue the support test in ReaderSevenSaturation2752.md on
the remaining copies. The estimate is one Lean module. The
key type need not be finite. The exact limit at each step is
the unchanged physical capacity of row 7.

## Worked argument

Start with the finite set A of positive nonsignalling copies.
Call a subset S of A reducible to if for every admissible
table U there is an admissible V covering A outside S and
preserving every hit of U in A. The whole set works, taking
V equal to U. Minimize the cardinality of S using this property.

For a key k appearing in S, suppose all its distinct answers in
S fit. Replace U at k by this support. This covers every member
of S incident to k and retains every old hit on the rest of S.
Apply the extension property of S to that replacement. Copies
outside S are covered irrespective of their old witnesses.
The result proves the same property for S with every copy
incident to k removed. At least one copy was removed, which
contradicts minimality.

Apply the extension to the minimizing table. A positive miss
outside S would now be covered with no previously covered
positive nonsignalling copy lost. This contradicts
seven_no_extension. Thus all positive misses lie in one set
whose every incident key exceeds capacity on that set alone.
Empty clauses persist, including the case of no incident keys.
It suffices to control the mass of such a set, or to bound
every such set. This quantitative estimate remains a gap.

## Installed population consequence

The estimate is one corollary in the same module. Use the
exact threshold B = 6 times (Q minus 6) times the size of the
carrier from #670. If each subset of A of mass greater than B
has an incident fitting key, the minimal residual has mass at
most B by contradiction. The previous bound then gives the
installed inequality by cancelling the two half factors
against floorQ squared. The heavy subset premise is a gap.

## Exact budget test after removal

The estimate is one additional theorem, using no change to the
budget. On any S with the extension property, test whether one
can delete a subset D of S of weight at most the budget and
allocate answers only on S outside D.

For necessity intersect the global deletion with S. Its mass
cannot increase by nonnegativity. The previous assignment still
covers the smaller demand since S consists of active copies.
For sufficiency extend the local answer table. It covers every
active copy outside S, and preserves all hits on S outside D.
Thus D itself is a valid global deletion. Applying this to the
minimal S proves an equivalence even when some keys remain
overfull. This avoids requiring that the entire residual be
cheap. The required allocation and its budget are still a gap.

## Connecting the finite proof

Use the finite extension theorem from ReaderFiniteCore2752,
specialized to the exact row 7 capacity. On active copies the
signal alternative is impossible. An installed answer witness
therefore gives a finite edge by pairing its key with the tag of
the copy. Conversely, the first component of the finite edge
is the tag equality needed to transport the retained answer.
This equivalence converts extension in both directions without
changing the active set, keys, costs or deletions. The estimate
is two interface lemmas replacing the local minimization proof.
