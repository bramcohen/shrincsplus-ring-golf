# A single interval for each overlap contribution

## Approach and estimate

RetainSparseMenu2752.menu traverses the same three indices three
times, changing only the degree tests and precision. Determine the
precision inside one sum, restricted to the contributing intervals.
In scripts/RetainOverlap2752.py the 333 sample queries at load 28
have 12602385 unfiltered positions and 102418 valid ones. The
script checks the ordered list of valid triples with their precision
against the separate branch tests. The counts include zero-valued
tickets.

## Proof

For a query (q,p,y,s), let r be the overlap, a the front degree and
h the front index. Put e = p−a+s+r, j = y−(h−r) with truncated
natural subtraction. A valid triple has

    0 ≤ r ≤ min(q,p),
    r ≤ a ≤ min(q,p),
    r + max(0,y−e) ≤ h ≤ min(a,y+r).

Indeed the old loop bounds give r,a ≤ q and h ≤ a. The gate adds
r ≤ h, a ≤ p, h−r ≤ y and y−(h−r) ≤ e. These imply all three
intervals and conversely the intervals imply each gate. In
particular r ≤ a and s+r ≤ e, so the two remaining index guards
are automatic. Use empty sums when the lower endpoint exceeds the
upper endpoint. The precision is high if a > 12 or e > 12 and low
otherwise. The two original high cases split disjointly according
to a > 12 and a ≤ 12 < e. Exactly one of the three branches can
pay. Its value is the same binomial times the same falling factorial
times the two elevated tickets. All rejected branches multiply by
zero. This holds for any input panels, even when p exceeds q.

Distribute addition over each original sum. At each index discard
the zero prefix and suffix. For any f vanishing outside [l,u)
within [0,n), u ≤ n, the sum through n equals the sum of f(l+j)
for 0 ≤ j < u−l. First remove the suffix by induction on n above
u, then use induction on the length after l. If u ≤ l the whole
sum is zero. Apply this to r, a and h in order. Consequently the
unconditional equality of menus lifts by substitution through
ticketsAt, the reversed tariff and the final score.

## Cost before Lean

Use one generic natural-sum truncation lemma, one distribution
lemma and one case split on the precision at a valid triple.
The proof requires no ticket computation or enumeration of loads.
The number of positions remaining per query is at most
C(min(q,p)+3,3), by counting 0 ≤ r ≤ h ≤ a ≤ min(q,p).
