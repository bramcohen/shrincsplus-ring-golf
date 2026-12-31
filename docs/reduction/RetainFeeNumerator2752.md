# Reconstructing a reduced tariff at 2,752

At the representative of the [fee key](RetainFeeKey2752.md) sum the
rank index j only to min(q,s+p). Higher terms have directRank zero.
Set

    extra = q-s-p-(b-p)
    dark = q-j
    recent = h-j.

These are exactly the accessed fields of the neutral cell, with the
representative's final argument already subtracted from recent. The
identity for recent uses j at most min(q,s+p).

For each a from zero through extra set k=recent-a and
n=max(dark-(D+a),k). The sleeping coefficient at i starts from bare(j,i)
and applies n adjacent linear combinations. Each step multiplies the
first value by 2048 and adds the next with weight 1 or 8 according to
whether the remaining k is zero. The length-n triangle needs n(n+1)/2
combinations instead of the 2^n leaves of direct recursion. For example
at n=28 this is 406 combinations. Induction on n proves the recurrence
by matching the adjacent pairs of the previous row.

Multiply by the joined group at (j,a,i), D! times the falling factorial
of extra of length a, and 2048^(4q-(D+a+n)). Sum over i through q, then
over a and j. The joined row identity interchanges the rank-mask sum
with those inner sums. Apply the original grid ceiling once at the
end, retaining the factor 256^0 in the common denominator by definition.
