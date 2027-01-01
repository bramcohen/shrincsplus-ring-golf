# One price test per offset multiplicity pattern

Let stamp o be the pair of o.1 and the six fibre cardinalities of o.2.
Patterns are elements of univ.image stamp. For every pattern d and
terminal center count n choose repAt n d with that stamp minimizing
orderedCount n within the fibre. The fibre is nonempty by membership
of d in the image. The selection depends on neither the guard prices
nor the width or trace apart from n.

```lean
theorem orbit_iff (hg : ∀ f, 0 ≤ g f) :
    ScalarQuote S c u g w ↔ OrbitQuote S c u g w
```

OrbitQuote keeps row nonnegativity and the same initial sets. Replace
the ∀ o test by the identical test on repAt (finalState u).2.2.1.val d
for each pattern d. The forward implication specializes. For the reverse,
pairHistogram is unchanged pointwise for words with equal stamp: matchBase
does not read the offset word and histogram reads only the six counts.
Thus their normalized masses agree. The chosen word has at most the
original allowance by minimality, equal length, and nonnegative guardUnit.
Multiply by the nonnegative row product. This remains valid when the
allowance vanishes or one row is zero.

For h from 0 to 4 the number of ordered words is 6^h. Each six-tuple of
nonnegative counts summing to h is realized by concatenating the indicated
copies of the six letters. By placing five separators among h+5 positions
there are (h+5 choose 5) distinct patterns. The totals are 1,555 ordered
words and 1+6+21+56+126 = 210 patterns. The numerical count is a paper
size estimate. The Lean equivalence uses the image itself and does not
depend on enumerating it. An arbitrary representative is unjustified
because the strict growth count can depend on order.
