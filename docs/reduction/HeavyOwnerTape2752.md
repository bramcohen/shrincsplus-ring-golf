# Exact initial set in the middle bill

Fix k, target core x, timeline l, guard order and offsets. Let u be
the width, q the helper count and c the incoming count of l at zero.
For each ordered guard list rewrite the inner average of HeavyTargetDate
as a uniform average over q tapes. A tape is Core k × Bool. It carries
its owner and directions 0 through 44. Exchange finite averages, splitting
off the target's last bit, and pair each helper core with its own last
bit by the product equivalence. The residual average over ranks, unused
owner components and the target's last bit is inside this tape average.
Keep the envelope, including its agreement on untested bits.

For a positive term the maximizing witness in the envelope has the same
cores. Its timeline equals l. At zero its helper is at the target exactly
when the two owner indices coincide. The physical count is below 34 by
allowed, so the residue in l is the actual count and the flag is zero.
Therefore the matching owner set S has size c. No conclusion about a
witness of value zero is needed.

Write Y for the tape type. On a fixed S, require owner equality on S
and inequality off S. The mass of each allowed tape on label i is

    μ_i = 1 / (m_i 2^45),  m_i = 1 on S and u−1 otherwise.

The multiplier outside the product of masses is
π_S = (u−1)^(q−|S|) / u^q. Indeed the product of m_i is
(u−1)^(q−|S|), by separating S and its complement. Thus
π_S ∏ μ_i = 1 / |Y|^q. Grouping by exact S gives the fixed target
as the sum over c-subsets of π_S times the conditional price, with all
guard lists still added inside. Summing π_S gives initial(k,q,l₀)
because there are choose(q,c) sets. Any common conditional upper
bound therefore costs just this initial factor. This also works at
c=0 and q=0.

For use in named_records use the path from the owner with the 45
given directions. At every date through 44 its position equals that
of routeOf on the core by induction. For a tested label the extra bit
is free, so it is essential to allow both possibilities. TapeCap at
time zero with owner key and horizon 45 follows by uniqueness from owner
and directions and the constant mass. On S the key can be dropped.
For horizon 44 split any common-prefix fibre on the last bit and apply
the same bound twice, cancelling the factor two. These are unconditional
starting caps on the allowed supports, prior to all contact observations.
