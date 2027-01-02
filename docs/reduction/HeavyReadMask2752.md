# Reading only the central interval in H2m

For [RetainedContact §2](RetainedContact2752.md), use the definition
of firstDiff from Uniform2752LargeFirstBits at af03faba05. On a word
of n oriented differences starting at s, firstDiff returns s+n if no
position at or after the entry r differs. Define the read set by
r ≤ s+i ≤ D, with i a valid position and D the returned date.

If two words agree on the read set of the first, both return D.
Induct on n. At n=0 the return date is fixed. If r≤s, position zero
belongs to the interval since D≥s, so both tests have the same result.
If r>s neither first test can succeed. On failure the original read
condition on successors is the tail read condition with s increased
by one. In particular the read sets are equal, so agreement is
symmetric even though the interval was defined from one word.

For actual directions first xor with the target. Xor by arbitrary
padding outside the read set is an involution since the set is fixed
by this operation. A fixed rank index and a run lookup depending only
on entry and D therefore give the same miss and carry. Apply this
componentwise over all runs, including entering draws, so intersection
of miss sets and the sum of carries are preserved. Any coefficient
depending on these outputs stays inside the sum.

For a fixed physical direction word, compatible completions form the
product over four coordinates of a singleton at each read position
and the full two bits elsewhere. The cardinality is 2^(4−L) for
L the cardinality of the read set. Thus the sum of a common price
times 2^L/16 over completions gives that price, also for L=0 or 4.
For a finite family of runs take the product of these completion sets.
The price may depend jointly on all masks. It is constant over that
product by the agreement lemma, so only the reciprocal multiplicities
need to factor. Keep any order choice as a separate index. Averaging
over permutations of l additional arrivals divides by l!, including
when two ordered draws have the same data. No division by a history
price or an assumed positive mask coefficient occurs.
