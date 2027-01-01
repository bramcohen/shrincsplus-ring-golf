# Deterministic retained path and the bracket-free local obligation

For [RetainedContact §§7–9](RetainedContact2752.md), a physical draw
determines a unique sequence of eleven labels, independently of
whether the first witness will be a triple. Use the counts of
helpers at the target site at dates 4z and 4z+4 and the cardinality
of the physical block-arrival set. Reduce counts modulo 34 and 15
to make this function total. On allowed draws the reductions are
identities by the first, second, center and arrival tests. In
particular no out-of-range draw is admitted by this convention.

For a time t the central miss condition says that every helper at
the center follows the target and has strictly smaller digit. This
is the criterion in LargeFirstAlphabet.misses at af03faba05. The
flag starts at zero and advances by doubling and adding one iff
the block contains such a miss with j<t≤35, modulo eight. This
test uses the physical miss before any fee waiver. Use the same
boundary function for both labels at a join.

The physical labels reflect the first nine blocks of MiddleBand:
rewrite entering by entering_eq, survivors by definition, and
arrival by the block event. Thus [HeavyStagePeak](HeavyStagePeak2752.md)
identifies the peak for either branch. Fix the rates at one endpoint.
A sufficient local inequality for each label sequence f is

    Pr(deepAt j, allowed, physicalPath=f) ≤ Σ_branch path(branch,f).

No peak restriction is needed inside this probability. At a specified
endpoint, restrict both sides to the f satisfying the bracket (the
test is independent of branch). The physical side is exactly the
probability of deepAt j and atPeak by uniqueness of the sequence.
On the right swap the finite sums, yielding the two exactBill terms
and hence MiddleBook.Covers. Applying this argument separately with
each endpoint's own tariff avoids comparing tariffs across brackets.
