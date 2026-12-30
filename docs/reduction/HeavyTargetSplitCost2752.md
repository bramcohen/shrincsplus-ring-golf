# Counting reflected prefixes by flipping one coordinate

Keep zero_count and first_count in HeavyTargetSplit2752 unchanged.
For d ≤ 6 write Z(d) for the seven-bit words with the first d reflected
turns zero. For i < 6 write F(i) for those whose first one is at i.
By the recursion for zeros, Z(i) is the disjoint union of Z(i+1)
and F(i).

Flip coordinate i+1 of the physical word. This is an involution. It
leaves bit zero fixed, so it preserves the reflection rule on every
turn. For j < i, both j and i are below 6, hence their remainders
are distinct and the flip preserves turn j. It negates turn i even
when reflection negates the stored bit. Consequently it preserves
membership in Z(i) and exchanges Z(i+1) with F(i). In particular
these two finite sets have the same cardinality.

Now |Z(0)| = 2^7 by the cardinality of a function space. Induction
using |Z(i)| = 2 |Z(i+1)| proves |Z(d)| 2^d = 128 through d = 6.
The bijection gives |F(i)| 2^(i+1) = 128 as well. The six-turn
limit matters because the indexing wraps modulo six. Both counts
follow without enumerating the 128 words separately for each index
and each predicate.
