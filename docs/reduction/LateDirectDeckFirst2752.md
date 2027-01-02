# RP-2. Contract the deck before the cohort schedule

The low-grade matrix paper forms each coefficient row after
summing over the two-way grade split, then batches its dot
product with a successor vector. When many rate multisets
share that vector, the exact sum can instead apply the
deck to the vector first. This also removes the need to
form the wide coefficient row for every multiset.

## Exact factorization at a grade

Fix a degree, block, width and next page. Set `d = j−k`
for an admitted low grade j. Use the two raised tag
classes and let c index the possible output bit, class
and count. Then the successor ticks `X_c` depend on the
source through the grade destination descriptor. In
particular they are independent of the split `e + l = d`.
The integer deck coefficients `K_(e,c)` come from
`byPacket` and `applyRow` at the fixed deck, input flag,
k and split `(e,d−e)`. Sum channels with the same raised
tag before using those coefficients.

Let `P_H(e,l)` be the coefficient of `E^e*T^l` in

```
∏_(a,b) in H (1 + a*E + b*T),
```

where H is the normalized rate multiset. By induction on
the list this is the coefficient expansion of the
installed schedule, since its visit is the identity plus
the two coordinate shifts. A coefficient with a negative
index is zero. In a natural-index implementation this
means guarding each zero index before the corresponding
predecessor lookup.

The normalized grade contribution is exactly

```
(Σ_(e=0..d) P_H(e,d−e) * T_e) / denominator(b,j)
    where T_e = Σ_c K_(e,c) * X_c.
```

The terminal denominator depends on b and j, so it may
stay outside the split sum. This is the original affine
expression by finite distributivity and `Packed.branchEq`.
All terms are nonnegative. The final quotient test uses
its usual common scale and exact ceiling relation.

The first contraction groups by `(j,i,k,descriptor)`
instead of `(j,i,k,H)`. Compute its `d+1` values together
using the installed `PairLite.vec` and the verified
no-carry guard. For each distinct multiset H in that group
the second contraction uses a vector of length `d+1 ≤ 11`,
instead of a vector of length `4(j+1) ≤ 44`. These shorter
products can also be batched using the same matrix proof
once the rational schedule coefficients have been placed
over a proved positive common denominator.

## Coefficient construction for the short products

Truncate the polynomial after total degree ten. Appending
a pair `(a,b)` updates each retained coefficient with
its old value, `a` times the previous E coefficient,
and `b` times the previous T coefficient. Truncation is
exact for the admitted grades because terms only increase
total degree. A multiset-prefix cache can supply the
needed grade vectors independently of the deck and
destination. Cache keys include the normalized pair
values. The same multiset for different ordered lists
uses the same polynomial. Ambient degree only affects
which grade and destination are used, subject to the
earlier normalized schedule proof.

## Small integer grade coefficients and exact scaling

Take `W = den u b` and let a and b denote the corresponding
raw integer pair coordinates. Compute integer coefficients
of `∏(1 + a E + b T)` with the same recurrence. At total
grade d every term uses exactly d raw coordinates, so
dividing the coefficient by `W^d` gives the normalized
coefficient. Identity factors contribute no denominator.
This keeps unused positions out of the integer scale.

If every raw coordinate is at most P and there are L
positions, then the coefficient of `E^e*T^(d−e)` is at
most `choose(L,d) * choose(d,e) * P^d`. Choose the d
nonidentity positions, then which e use E. Each of the
resulting monomials contributes at most `P^d`. With
L ≤ 28 and d ≤ 10, the installed rate cases give these
uniform bit bounds for the low schedule inputs before
their deck multiplication.

| Block and width | P | Maximum bit length |
| --- | ---: | ---: |
| 1, width 16 | 120 | 101 |
| 1, width 32 | 248 | 112 |
| 1, width 64 | 504 | 122 |
| 2, shared width 16 | 120 | 101 |
| 3, shared width 16 | 240 | 111 |
| 4, shared width 16 | 3,840 | 151 |
| 5–9, shared width 16 | 8 | 62 |

These follow by maximizing the binomial upper bound at
each d over e and then over d. Opening root rates are
handled separately. A packed second contraction can
use these bounds together with a checked bound on T.

Let `R = 16 * radix b` and `C_d` be the integer result of
the second contraction. Its normalized grade value is
`C_d / (4*R^(k+1)*(W*R)^d)`. Hence summing all grades
through a common maximum D uses the numerator
`Σ_d C_d*(W*R)^(D−d)` and denominator
`4*R^(k+1)*(W*R)^D`. This is an identity in the exact
positive normalization. It provides a scale for the
grade sum before combining the invoice and pool terms.

## Structural comparison on the tighter quotient directory

Use the same tighter representative enumeration as
`LateDirectGradeMatrix2752`, keeping the raw destination
descriptors. At each degree and page count `4(j+1)*(d+1)`
scalar products per distinct `(j,i,k,descriptor)` for
the first contraction and `d+1` per distinct full grade
key for the second. For the previous order count the
first weight once per `(j,i,k,H)` and `4(j+1)` per full
key. These counts are before zero pruning and include
the three page-one widths and all nonterminal suffix
pages. Roots, pools and invoice work are excluded.

| Tighter directory | Formation in the previous order | Value products in the previous order | First products with the deck first | Second products with the deck first |
| --- | ---: | ---: | ---: | ---: |
| n = 7,…,28 | 1,207,793,568 | 226,203,000 | 49,056,456 | 44,601,764 |
| n = 28 | 80,085,560 | 14,601,064 | 3,284,240 | 2,865,910 |

These counts compare the two exact local evaluation
orders without assuming any across-page or across-degree
coefficient cache. The polynomial recurrence adds work
in either order. Keeping each distinct `(d,H)` grade
vector once within a page would give 8,120,346 short
coefficient slots over the full family, or 522,390 at
n = 28, summed over the relevant pages and widths.
Further caching changes that work and the live memory.

The proposed order has 912,786 first matrix-vector
products and 1,205,026 second products at batch size
16 over the full family. At n = 28 the corresponding
counts are 56,428 and 75,802. The first packs at most
11 rows of width 44, while the second packs at most 16
rows of width 11. The count does not convert these
products, shifts or accumulations into a kernel timing.

## Checker boundary

Evaluate the first contraction once per destination group.
Build or read short polynomial grade vectors for its
multisets, compute the second products, and update the
corresponding row accumulators. The existing high/pool
proof and invoice comparison remain separate. This is an
alternative schedule for the exact low part of the same
certificate. It adds no change to the original root
numerator and overlaps the earlier packed matrix route.
