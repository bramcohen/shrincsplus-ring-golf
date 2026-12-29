# Projecting the final catalogue before expansion

## Approach

For the last rank of [the width bill](Uniform2754WorkerThreeWalkBill2752.md)
use the direct powers from [MenuRank](scripts/Uniform2754WorkerThreeMenuRank.py).
Prove their price equality by projecting a single triple of exponents
out of the original [packet](../../src/Uniform2754ChainRimPack.lean).
This permits extraction of every j at one (s,p,y) from one short
word for each of sixteen input masks. Keep the signs and the final
rounding at their original places.

## Estimate

At total degree 28 the cube of index slots has 24,389 positions.
A single projection has just 29, a factor of 841 in the length of
each word. This comparison concerns one triple. If many triples
are wanted the projected words can share powers. There are 1,956
histogram rows across sixteen masks. The [small check](scripts/RetainLastProjection2752.py)
compares all 2,240 prices at total degrees zero through four with
the original three-index packets. It also checks the carry bound
through degree 28. A shared bound suffices for every input mask.

## The projection identity

Let q=s+p, y≤p, l=p−y, q≤28, j≤q. Use R=2025 and X=2^560.
For each input mask take its R original lines. Write a,b,c for
the three polynomials of degree at most one on a line. Let

    F(T) = Σ a(T)^s b(T)^l c(T)^y
    C = choose(q,y) choose(q−y,l).

All coefficients are natural. Each polynomial at one is at most
the line size, bounded by 620000 by the profile certificate.
Consequently F(1) ≤ R·620000^28 < X. The j-th digit of F(X)
is the j-th coefficient of F. By the existing batch identity
applied at unit weights the digit at

    j + (q+1)(l+(q+1)y)

in the old sum of packets is precisely C times this digit. The
catalogue limb identity transfers that statement from profiles
to buckets. The projected word itself is computed on buckets by
grouping equal lines before taking powers. For each original
index the row check identifies the row selected by its bin with
the profile line. The frequency lemma identifies the stored
multiplicity with the size of that fiber. Regroup the sum by the
bin map and use the digit evaluation identity of each linear
polynomial. Empty fibers contribute zero. This uses only existing
bucket certificates.

## The final price

The orientation coefficient of a pair of masks is independent
of the triple. Sum the sixteen digit equalities with their signed
coefficients. The old signed numerator is C times the new one.
Since C is a positive natural, this also holds after taking the
positive part once. The old denominator is C times

    D = (16R)^s (16R·4096)^(l+y) R.

For any natural A and positive D,C, the two quotients
(CA+CD−1)/(CD) and (A+D−1)/D agree using integer division.
Indeed either quotient is at most a natural n exactly when
A≤nD. Use the strict comparison against n+1 and cancel C.
Take A to be the positive part times the price unit. This proves
the identical upward-rounded final price for all allowed triples.
For j>q the guarded price is zero in both versions.

## Cost of the proof

Keep polynomial powers, masks, bins, counts and denominators
symbolic. Check just the fixed 560-bit inequality and the radix
at the last slot. Use separate declarations for digit extraction,
grouping, the signed sum and the quotient. No kernel proof
evaluates a packet power at an actual catalogue or expands a
2025-element sum. For invalid triples retain the original lookup
when installing this equality in the table.
