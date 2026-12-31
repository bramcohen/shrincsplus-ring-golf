# Two packed sweeps for the wide dot table

W19.28 replaces the W19.25 storage and iteration plan. Keep
its pure_step and mixed_step proofs, cutoff, and pointwise
transport to the existing check. This is independent of the
selection step in W19.26 or W19.27.

Use X=12321, Y=10000, B=2^896 and the reversed packing
P(L,f) from ReaderSmallPacked2752. Here L is the largest
index, so the word has L+1 digits. The new lemma needed in
addition to pair_pack is as follows.

```lean
theorem sub_pair_pack (B L c d : ℕ) (f g : ℕ → ℕ) (hb : 1 < B)
    (h : ∀ i ≤ L+1, f i < B)
    (step : ∀ i ≤ L, c*f (i+1) = g i + d*f i) :
    c * (revPack B (L+1) f % B^(L+1)) -
      d * (revPack B (L+1) f / B) = revPack B L g
```

For z=P(L+1,f), z modulo B^(L+1) drops the first digit,
and z divided by B drops the last digit. These follow by
splitting off the indicated term, using h to bound the
residual part in each division. Multiply step by B^(L−i)
and sum for i from zero to L. Distribute both scalars over
the sums and cancel the second summand by natural subtraction.
This proves the formula without a signed representation or
an assumption that subtraction distributes over sums. To
read the result by fields we separately need g i < B.

## Bounds

Take n ≤ 28 and t i < 2^256 from get. The weighted sum of
the coefficients of each pure factor is 15X+Y, and of each
mixed factor is aX+bY. Both are at most 96X < 2^21. Thus
each D(k,m) of W19.25 is at most

    2^256 (15X+Y)^k (aX+bY)^m ≤ 2^844 < B.

Indeed replace t(i) by 2^256 in the nonnegative dot and
distribute the powers over the factors, or equivalently
evaluate the degree-k+m homogenization at X,Y. The same bound
applies to shifted pure dots on the in-range prefix. The
five pairs (a,b) satisfy b ≤ 15 and a ≤ 15b. At every mixed
step b D(k+1,m) is below 2^848 and the subtrahend is at
most this product by mixed_step.

## Evaluation

Skip all sweeps when n < 9. Otherwise start with P(n,t).
For i descending from n to zero append the top field z/B^i
to an accumulator by multiplying it by B and adding the
field. When i is positive, replace z by

    (15X floor(z/B) + Y z) mod B^i.

By pair_pack and pure_step the vector after r updates consists
of the pure dots of degree r against the shifted inputs. Thus
the completed accumulator is P(n,k ↦ D(k,0)).

Store this word as column zero. For column m with i=n−m
positive and word z, store the next column as

    b (z mod B^i) − (15b−a) X floor(z/B).

Apply sub_pair_pack with L=i−1, c=b, d=(15b−a)X and the
W19.25 mixed_step identity rearranged using a ≤ 15b. Induction
on m gives column m equal to P(n−m,k ↦ D(k,m)). Read the field
at index n−m−k from the low end. Keep columns shared across
all k and retain the original low table at k+m ≤ 8 for the
actual rounding. In particular the wide triangle still needs
its own low-degree intermediates.

## Evidence and price

The extended scripts/ReaderSmallMoments2752.py compares every
computed packed field with the scalar recurrence, and all
72030 used wide dots with the direct sums at 315d20a4c. In
588 calls it took 7770 pure and 7770 mixed word updates in
place of 165480 scalar updates. The derived word SHA256 is
83d32ad8189b1f37c327111c24b038369f40c3e78ef1c3d0fd32331521e95db1.

Budget +21000 B total including the W19.25 identities and
packing lemmas, 0 μG, and zero CPU credit until a queued
measurement confirms sharing and peak memory. Do not add the
W19.25 price. If W19.27 is also selected, count any common
packing lemmas only once after measurement.
