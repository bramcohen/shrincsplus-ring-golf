# Computing the single-token loss counts in 16-bit lanes (6.2.2.13)

The alphabet is already a natural number z with n slots in base
D = 65536. Put U = (D^n−1)/(D−1). For column j below four and
target digit t below 16 define

    col j = (z >>> (4*j)) &&& (15*U)
    less j t = ((U*(15+t) - col j) >>> 4) &&& U.

For a required set S form the bitwise intersection of less j t_j
over j in S starting at U. The helper count L(S) is the resulting
natural number modulo 65535. This works on repeated words without
coalescing them. The low four bits after shifting select the desired
digit in every lane. Each subtraction has operands 15+t and h in
that lane. Its result is between 0 and 30 with bit four set exactly
when h<t. Thus there is no borrow or spill. The intersection has
only 0 or 1 in each lane. Since D is 1 mod 65535, the remainder is
the count, using n < 65535. The empty subset gives n.

To get the five profile pairs at each S use JointWordLaw with these
sixteen L values. In particular at r=4 the pair is (0,16n). Build
the sixteen intersections recursively by adding each date to all
previous subsets, so there are 15 intersections per target, not
a scan over pairs of words. Only the scalar counts need to survive
into the profiles. The input order of the four books currently has
134,180,375,315 runs respectively (the same as their distinct word
counts). Adjacent grouping suffices and has no correctness dependence
on this observation.

## Pre-generator estimate

For the 1004 targets this costs 4016 parallel comparisons, 15060
intersections and 16064 small-divisor remainders, on at most 32400
bits, plus four column extractions per book. The straightforward
profile formula still has 80320 pairs and up to 160640 day terms.
This is an operation estimate. Benchmark the scalar kernel cost
on small synthetic samples before deciding whether to generate all
four books. No actual alphabet evaluation in Lean is required here.
