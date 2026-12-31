# Combine equal triples before the PairBatch double sum

Work at cae8a714ff with PairBatchFast.fastBlock. Its two sums
contain repeated packed triples. They can be combined before
forming any pair of triples. W19.15 changes only the supplied
answers and is independent of this change to the calculation.

## Invariant

Use the original PairFast.Triple, with equality decided on its
three Nat fields by conjunction. A row is a pair of a Nat weight
and a triple. For any function F from triples to naturals write

    score F L = (L.map fun p => p.1 * F p.2).sum.

Define addRow w x L to skip zero weight, to return [(w,x)] on
the empty list for positive weight, and otherwise to inspect the
head (v,y). When x=y replace that head by (v+w,y) and leave
the tail untouched. Otherwise retain the head and recur on the
tail. The exact universal insertion statement is

    ∀ F w x L, score F (addRow w x L) = w * F x + score F L.

For zero weight this is the additive identity. Induct on L for
positive weight. The empty case follows by the singleton sum.
In the equality branch substitute y for x and distribute the
multiplication over v+w. Commute the two summands. In the other
branch the induction hypothesis on the tail and associativity
and commutativity of addition move w * F x past v * F y.

Let collect fold from the right with addRow starting from [].
The insertion statement proves by list induction

    ∀ F L, score F (collect L) = score F L.

In the same induction the keys in collect L are exactly the
keys of positive-weight rows, without repetition. Inserting
zero changes none, a matching key preserves the support and
positivity, and the first unmatched key reaches the end only
if absent. This second invariant prices the work. Only the
first is needed by the equality proof.

Set rows m = wr.map (fun p => (p.2, fastCode m p.1)). Then

    block m n =
      score (fun x => score (fastTwo x) (collect (rows n)))
        (collect (rows m)).

Apply the universal statement first to the outer score with
the inner score fixed, then under the lambda to the inner
score for each x. The resulting expression is fastBlock.
Precompute each of the eight collected lists once as a closed
term. If reduction does not share these across the checks,
give each mask a separate equality to a reified collected
list and rewrite with it. Do not drop zero-weight words from
the inner packing of words 14 or change any digit indices.
Only rows of the weighted outer sums are candidates.

## Exact pilot

Enumerate x=0…9, y=0…min(12,19−x), z=19−x−y in that order.
Zip the resulting 127 words with wt14 from Match_CodeWBase.
Expand each comparator word by its multiplicity, giving 255
entries. With mask bits of weights 1,2,4 in tuple order, compare
a row (X,Y,Z) to each expanded word (x,y,z). Pack each Boolean
at bit 9*k for comparator index k, starting at zero.

* Field a requires X>x, Y>y and Z>z only for enabled bits.
* Field b requires X>x when bit 1 is set, bit 2 clear, and
  excludes Z=0 together with y=12 when bit 4 is set.
* Field c requires bit 1 clear.

Group the positive row weights by the resulting triples. My
group sizes in mask order 0…7 were 1, 10, 13, 100, 20, 98,
85, 1. I applied fastTwo with dot equal to bitwise AND reduced
modulo 511. All 36 integer sums matched the original v00…v77
lower triangle in PairBatch0…5. Summing the products of the
two group sizes gives 67542 pair terms versus 36*127^2 =
580644 originally. This is a count before kernel caching.

## Price

W19.17 reserves 6000 B for the fold, equalities and calls.
Use the direct closed terms for this budget. Reified lists
would require a new size quote. Allow zero CPU credit pending
a comparison of both elaboration and replay, including triple
comparisons and peak memory. The potential gain is 513102
fewer pair terms. Kernel sharing may already avoid equivalent
work, and the linear searches can consume the saving.
