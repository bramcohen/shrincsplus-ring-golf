# W19.72 Prove the FastPairs scalar checks from the histogram checks

At cae8a714ff the two developments in Alias29ContactsReplay and
Uniform2752FinalPGuardHistReplay evaluate the same 165 by 165
pairs with the same weights. Use the eleven checked histogram
batches to prove the eleven scalar equalities. Preserve all scalar
statements, including pairCounts. This removes one traversal of
the pairs from kernel decisions when both consumers survive.

## Common witness

Set B = 2^24 and F(j) = rebate (j/2) · 2^(64·(j%2)), with the
original natural subtraction in rebate. A list L of pairs (j,w)
represents the triple

    Z = ∑ w·B^j,   V = ∑ w·F(j),   M = ∑ w.

Use list map and sum for these three quantities. The empty list
represents zeros, append adds triples, and multiplying every weight
by t scales all three components. Each identity follows by list
induction and distributivity. A singleton represents an atom:
at j=2x the first two components with unit weight are atom20 x
and rebate x. At j=2x+1 they are atom11 x and 2^64·rebate x.
This follows by shift multiplication and exponent addition.

In histCombine and combine use the same twelve weighted atoms.
The even indices correspond to g0,g1,g2 with weights 4,4,8.
The odd indices correspond to g3,g4,g5,g6,g7,g8,g9,g10,g2 with
weights 40,8,8,8,8,4,4,8,8. Thus the pair has mass 112 before
multiplicity. Scale by multiplicity i times multiplicity j, using
the empty list when this is zero. Induction over the two row and
block recursions now gives a witness for histPairBlock lo n and
block lo n with mass

    112 · (sum of multiplicities from lo through lo+n−1)
        · (sum of the first 165 multiplicities).

Use a separate small decision for the two scalar sums per batch.
The second sum is 255 and the first is at most 255. Hence each mass
is at most 7282800, strictly below B. The witness is existential in
Prop and never has to be materialized by the kernel decisions.

## Projection without a separate support bound

For arbitrary f define read 0 f Z = 0 and

    read (n+1) f Z = (Z%B)·f(0) + read n (fun j => f(j+1)) (Z/B).

The exact target for the generic reader in the FastPairs namespace,
writing packed, mass and score for the preceding list sums, is

    theorem read_eq (n : Nat) (f : Nat → Nat) (L : List (Nat × Nat))
        (hm : mass L < B) (hz : packed L < B^n) :
        read n f (packed L) = score f L

At zero fuel, packed L < 1 implies all weights vanish, since B^j
is positive. In the successor case split off all entries at index
zero with total weight a. Decrement the positive indices in the
remaining list to obtain T. By induction on the list,

    packed L = a + B·packed T
    score f L = a·f(0) + score (fun j => f(j+1)) T
    mass L = a + mass T.

Since a < B, the remainder is a and quotient is packed T. The
quotient is below B^n by the input bound and mass T < B, so the
fuel induction applies. This avoids proving a pointwise bound on
all the g functions.

For each scalar batch rewrite the witness's packed value with its
histogram theorem. Check that literal below B^628 and evaluate
read 628 F on it by kernel decision. The lemma gives precisely
the original batch equality. Move the histogram declarations and
proofs before the scalar batch proofs in a common dependency or
split off the two shared definition groups first. Keep the old
module names as import entry points and avoid a cycle. No proof
may depend on an unchecked equality of the generated tables.

Run python3 -I -B docs/reduction/scripts/ReaderGuardProjection2752.py.
All eleven projections match the existing scalar targets, with
6908 field reads. The two components of the total are 71034368512
and 129751688324. This works with the original histogram literals
or W19.70. Reserve +13500 B for the generic lemmas and integration,
0 μG and zero CPU credit pending paired measurements including the
common dependency, kernel checks, peak memory and printed axioms.
