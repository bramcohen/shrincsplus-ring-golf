# Sharing the front overlap sum at load 2752

## Approach and estimate

For each front menu, factor the sparse join before choosing a rear
mask. At load 17 and count 5 a single narrow join of one front and
rear took 45 to 51 milliseconds on the test machine. Each front is
read by up to sixteen rear masks with additional choices of the
isolated limits. The expensive loop over overlaps can be shared
between those choices. Compare exact sparse rows on both sides of
the degree-twelve cutoff before using the factoring in the price.

## Derivation

Fix q and count k. A front term has degree n, no fresh count,
flag h and value X. A rear term has degree e, fresh count a, flag
j and value Y. Write w=e−a. In the original sum the overlap b
runs from max(0,n+w−(q−k)) to min(h,w). Set u=n−b and t=h−b.
The output degree D=u+w and flag i=t+j are independent of b.
In particular 0 ≤ t ≤ u and 0 ≤ D ≤ q−k. The reverse change of
variables is n=u+b, h=t+b, e=w+a. It recovers exactly the original
pairs when n ≤ q−k, a ≤ k, w ≤ q−k, b ≤ w and the flag and degree
conditions hold. Keep the original low-degree and high-degree tests
on n and e, before any summation.

For fixed w, u, t precompute the sum over b of

    X * choose(t+b,b) * falling(w,b) * 2^(42(w−b)).

For each eligible rear term, multiply that sum by Y and by
2^(42(2q−D−e)), and add it at (D,a,t+j). Both exponents are
nonnegative and their sum equals 42(2q−n−e). Thus every product
has exactly its original weight. For a narrow evaluation both n
and e must be at most twelve. For the high evaluation, if e exceeds
twelve use all n, otherwise use only n above twelve. The two cases
partition all products without a duplicate. The same precomputed
sums can serve all masks with the same front, k and degree test.

## Checks

The script RetainOverlapSeries2752.py compares the regrouped join
with the original sparse join on synthetic rows with distinct high
and low values. All 68987 coefficients in 116 comparisons agreed,
covering loads 6, 12, 13, 17, 19, 20 and 28.

For q=17, k=5, d=0, m=1 and r=0 or 1, the full coefficients also
matched the original calls on the actual rear masks 1, 7 and 15
with limit zero. With menu inputs already computed, these six joins
took 4.5 to 7.5 milliseconds each including the high region. The
load-ten run in RetainPartition2752.py reproduced the three earlier
numerators in 69.77 seconds using 362,332,160 bytes maximum resident
memory. This was close to the previous 69.92 seconds.

## Natural sum used in Lean

The Lean ticket reader fixes output degree p, flag y and fresh count
s. In the preceding notation these are D, i and a. The old series
runs over b then n with b ≤ n ≤ min(q,p). Put n=u+b. The triangle
u+b < M, where M=min(q,p)+1, may be summed in either order by
extending it with zeros to the square of side M. For this triangle
the rear degree is e=p−u+s. Put h=b+t. The old h interval becomes
y−e ≤ t ≤ min(u,y), with natural subtraction, independent of b.
The rear flag is y−t. Swap the b and t sums, now rectangular.

For each of the two possible menu sizes, sum over b < M−u with
that size selected by n and e. The front value is its elevated
coefficient times choose(b+t,b) and falling(e−s,b). The elevated
rear value at (e,y−t) can be factored out of the b sum. This uses
the original separate elevations rather than splitting their power
as in the Python test. For fixed p,s and menu size the front sum
is independent of the rear mask. Its proof uses only distributivity,
a shift of interval endpoints and the two sum exchanges. No large
numerical reduction is needed.

## Substitution into the correlation

Use shared in place of clipped and shortRear in place of rear with
the ledger. Before forming the reversed front word, test the sum of
the rear vector already used to choose the stride. When the sum is
zero, all its natural entries are zero, so the packed rear word is
zero at any stride. The product and every extracted digit are then
zero, even for an out-of-range read. This case needs no front word.
For a nonzero sum keep the same stride and product. This guard can
skip fifteen front words in the empty last-rank example. It costs
one zero comparison on an available sum. The two component identities
and the zero-word argument give equality of the columns for every
index. The transforms and the tariff ceiling are unchanged.
