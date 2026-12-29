# Simultaneous completion and placement at 2752

## Approach

Use [ReaderGuards §2](ReaderGuards2752.md) with a finite uniform index E
for the preceding exterior choices. Use J for the pair of halves. For
each (e,j), replicate the conditional completion kernel on a nonempty
finite index C(e,j). Put all these coordinates in a product, including
unused coordinates for other e. Services read only e. This allows the
completion sizes to vary with both e and j.

## Estimate

There is no rounding term. The exterior has size
|E| times the product of |C(e,j)|. Every fixed (e,j) sees each local
index with multiplicity the product of the remaining sizes. This is a
counting proof and never enumerates the product.

## Proof

Write Ω for E times that product. For any rational test of the selected
outcome at j, split the product at (e,j). Average over all the unused
coordinates first. The result is the average over e of the local
conditional means. This also works for tests recording both key and
atom. A predicate constant over local completions and halves factors
through the first projection of Ω.

For the raw table, refresh assignment and private tape together, the
physical input required is the single-pair placement law for every j.
It says the preceding average is the base draw for all nonnegative
tests. Hence every j gives a replica with the same index Ω. Fix one
reference pair. Test equality of the replicas on each singleton and
cancel the common positive denominator. Match the equal-size fibres
separately and combine these matches into a permutation of Ω at each j.
Keeping j unchanged gives the source equivalence. For the destination
first exchange the selected local coordinate, leaving all others fixed.
Injectivity within each local fibre gives injectivity on the product.
Compose with the source equivalence. The construction does not need a
single exchange that works for every pair.

For the exact unusable count, test the replicated key distribution on
the complement of usability. Factorization cancels both halves. The
same probability under a represented leaf law is its sum of unusable
weights. Both rationals are nonnegative, so equality survives removal
of the real and extended-real casts. Multiply by |Ω|.

The single-pair placement and atom laws and the independence of the
mask from completions and halves are physical inputs. The permutation
argument does not infer these from averaged correctness across pairs.
