# Closed marked word tables for the D1 terminal cuts at 2,752

## Approach and size

The word step of IncompleteEndFold needs the joint distribution of
the mask, survivor count and marked count. Replaying a transition
from every mask to every other mask would introduce a factor 256 per
state of the count calculation. The same superset transform as in
IncompleteWordZeta leaves just 16 independent polynomials. The
marked count can be handled by a binomial factor. This also removes
the need for one state table per intermediate fresh label.

At cut 36 the first word is used only at zero incoming centers. For
fixed mask and underlying word it requires 435 pairs of marked and
unmarked counts through total degree 28. In the guard word for cuts
36 and 40 one may have up to 28 incoming centers, giving 4,495
triples before collecting survivor counts. The bill at the guard is
a linear combination of the first five binomial moments in that
count. Computing the full distribution there can therefore be
avoided by retaining coefficients through degree four after the
substitution X = 1+Y. In fact the coefficient of Yᵈ then multiplies
each input coefficient at Xⁱ by choose(i,d), exactly the weight in
billOf. This is a possible evaluation strategy for the formula below.

## Coefficient identity

Fix a failure mask S. For a law L write

    H(L) = Σ_{M ⊇ S} ( L(M,false) + X L(M,true) ).

For a fixed underlying word of fee f and comparison probabilities p,
write A = H(live p 0), B = H(L₀) and C = H(L₁) for the center,
unmarked and marked fresh laws respectively. With k centers, n
fresh labels and r marks, the superset sum of endDist at survivor
count i is

    [Xⁱ] (f Aᵏ B^(n−r) Cʳ) · choose(n,r) / n!.

At n = 0 this follows from start_zeta for r = 0 and vanishes for
positive r. A new unmarked label multiplies by B, a marked label
by C. This is push_poly on the two terms of mpush. Both terms carry
the divisor n+1. For r = 0 only the first occurs. At r+1 combine
the two adjacent binomial coefficients by Pascal's identity. The
unmarked term is zero when r ≥ n, before simplifying the truncated
subtraction in the exponent.

Apply mobius to these sixteen sums and sum over the underlying
words to recover tableOf. The equality is over the rationals so
signed intermediate values are permitted. If using upper bounds,
the negative terms require lower bounds or an exact evaluation.
No sign assumption on the transformed summands is needed.

The check script `python3 -I -B docs/reduction/scripts/d1_end_zeta_2752.py`
compares direct mask intersection with superset multiplication,
binomial weighting, and inversion on two integer examples. It clears
the n! divisor on both sides and includes impossible marked counts.

For a project-data check it also reconstructs every one of the 315
comparison laws in spec32, in lexicographic order. At cut 36 the
unpaid guard word has offset four. Use a = 0 and e = 8. The price at
offset i has unmarked component one and marked numerator ceil(N/2ⁱ)
on tier N = 2¹²⁸−59. Clear a denominator of 16·2025 per center,
32·2025·N per fresh label and 2025 on the word fee. Check k = 0,1 and
n = 0,1,2 at every mask, survivor count and mark count, including
one count above the mark support.
