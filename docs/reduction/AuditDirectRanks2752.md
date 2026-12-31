# Review of unrestricted and zero-late ranks

**Sound** for DirectOpenRanks2752 at 7f9ca4ec26 and
DirectZeroLate2752 at 8c40dede8b, for the specified installed
histograms. The numerical check below is independent of the load-22
end-to-end comparison. I did not extrapolate its price to other loads.

## Coefficients

Fix the target word before projecting to the mask. For a candidate
word with strict-test failures at F, the indicator that it passes
the projected comparisons is the product of x_i over F. Open
threshold 9 exceeds every digit in this book. Thus summing over
candidates gives a nonnegative coefficient polynomial. This applies
to prefix, single-position and suffix tests. Powers of a variable
are harmless because the evaluation points are Boolean.

In SixRank.profile and offered, adding the single-coordinate CDF
with factor 32 is exactly the change from thin to full. A−B consists
of the first two offers. Write U for one phase's product before
multiplying by the center power. Then

    U(t) − U(t+1) = A^(n−t−1) B^t (A−B)    for t < n.

Each of the three factors increases coefficientwise from thin to
full, so this difference also increases. This proves both required
inequalities, including the phase difference before rounding.

For support F the signed sum at m selects precisely Fᶜ=m by pairing
supersets differing in a fixed free bit, with no contributing sets
when m intersects F. This is a positive coefficient projection for
every mask individually. It commutes with extracting the survivor
digit and summing the target frequencies. Thus each lane decreases
weakly with t at fixed k,n,j,m. Listed.exact identifies both catalogue
readers, since the short case is used only at t=0. The denominator
and scale are fixed across t. Nat clipping, upward division and
zeroing the final true lane preserve the comparison. Induction on
peakNat therefore gives the claimed seventh-stage maximum at zero,
also when n=0. This does not change the eighth-stage rear peak.

## Opening the empty mask

The empty-mask projection selects full-support monomials. Evaluation
at all ones includes every monomial. At open threshold the center
is 15+J and the four survivor slopes are 2,4,8,16 after dividing
by 1445. Constants sum to 98 and 40 on all and late slots, becoming
226 and 104 at full price. The total at J=1 is at most 256 per
factor, so 256^28 fits the radix 2^256. Coefficientwise domination
prevents a borrow in the subtraction. The target frequencies remove
one radix and the c normalized factors remove the others. Subtracting
the shift 32+8n from 4c+12n gives 4c+4n−32, plus one for the difference.
Coarser upward rounding dominates the finer dyadic bound because
32+8n ≤ 232 < 500.

In SourceDirectTransform2752 the coefficient of X^n after E=L=X
is the disjoint sum over e+t=n. Subtracting the retained low-t
terms therefore recovers a natural coefficient. No term with larger
L degree contributes to a smaller one. Fixed c,x,j and output flag
give the same residual exponents, so the grouped price dominates
termwise. Stage two still needs the specified age-two update.

## Replay

With the scripts at 8c40dede8b I paired triples(16,7,0) with
triples(16,7,2). Before division I checked nonnegativity and
monotonicity in t of both signed lanes for all 16 masks. After
rounding I checked the open rows against all 4329 triples and
94185 survivor cells and recomputed the maxima of the 15 nonempty
masks. The independent zero-late calculation matched all 8385 rows
with digest
`3f6b18c1e2ddf4e2737c3b6ca8a777a42ad96d2b411c1defb85328dfbe82e862`.
Summing the specified counts gives 438138, 154155 and 100404 products
and 4329, 809 and 485 rows respectively. The last 485 include 401
slots using the elementary open formula for the prefix. Their
masked counterparts are still required separately for the peak.
