# RP-2. Batch grade subtotals with the same successor vector

The destination descriptor in `LateDirectGradeReuse2752`
identifies a common successor vector even when the
coefficient rows differ. The installed `PairedMatrix`
proof already lets one multiplication compute all their
exact grade subtotals in a batch.

## Exact extraction

Fix a degree, block, width, next page, grade j and
destination descriptor. Let `x` be the successor vector
of length m = 4(j+1) and let `a_r` be the vector of
nonnegative integer numerator coefficients for one
distinct subtotal. The established normalization puts
these numerators over the corresponding positive scale.
No coefficient or scale is changed by the batch.

For a batch of p vectors, take a power of two B and form

```
A = Σ_(r<p) Σ_(v<m) a_r(v) B^(m*r+v)
X = Σ_(v<m) x(v) B^(m−1−v)
Z = A * X.
```

At exponent `m*r + m−1`, the expansion of Z selects only
pairs from row r with equal coordinate index. Indeed
equality of exponents reduces to `m*(r'−r) = v'−v`,
and the magnitude of the coordinate difference is less
than m. For any output exponent, fixing the coordinate of
X fixes the absolute coordinate of A. Thus the coefficient
of any exponent is a sum of at most m products. The bound
`B > m * max(a) * max(x)` suffices to prevent all carries.
Decoding the selected digit gives the exact subtotal.

The installed `PairedMatrix.gemv_eq` has the same packing
and extraction and proves it with a stronger guard.
Use `B > (Σ_(r,v) a_r(v)) * (Σ_v x(v))` to reuse that
proof unchanged. A checked bound on the maxima also
implies this guard when `B > p*m*m*max(a)*max(x)`.
`PairLite.rowPack` and `rightAcc` identify the executable
packing functions, and `PairLite.vec` computes Z. Compute
Z once for the entire batch, then decode every field.
Calling `PairLite.dot` independently per row proves the
individual results but does not by itself establish
reuse of the packed multiplication during reduction.

For a batch with p ≤ 16, the `A` word has at most 704
base-B digits and `X` has at most 44. The product has at
most 747 digits under the no-carry bound. A pilot can use
batch-local bit bounds and consume the product before
moving to the next batch. When the checker uses the
existing guard, choose the radix from a proved bound before
forming the product. These are integer widths in radix
digits. They exclude exponentiation or shift overhead,
coefficient input storage and retained row sums.

## Batch counts on the previous directory

After the exact grade-key deduplication, group distinct
subtotals by `(j,descriptor)` within each degree and
page. With up to C coefficient vectors in a batch, a
group of size p needs `ceil(p/C)` packed products. The
resulting counts for n = 7,…,28 include all eight shared
nonterminal suffix pages and three page-one widths.

| Earlier directory | Distinct grade subtotals | Batches of up to 16 | Batches of up to 32 |
| --- | ---: | ---: | ---: |
| All tags | 11,883,596 | 839,474 | 486,317 |
| Maximal tag vectors | 3,786,342 | 276,822 | 167,265 |

These are structural counts before zero pruning. Each
packed product is larger than a scalar product and still
reads its coefficient inputs. The destination vector may
be shared across batches, and each subtotal still needs a
digit extraction and accumulation. Reusing coefficient
generation in this destination-first order requires a
batch schedule or a bounded coefficient cache, since it
is a different key. This paper establishes exactness and
operation counts. It does not establish a Lean runtime,
a packed size saving, or a passing maximal-tag budget.

## Tighter directory with exact tag and age identifications

Use the candidate shapes and representatives of
`SizeLateExact2752` at `bd1f1a3c07554843c86f1780463cb3a81710689f`.
At each nonterminal page, enumerate the distinct source
representatives, then use the same rate key and raw
destination descriptor. Equal raw descriptors suffice for
the batch. Identifications at the destination can permit
additional sharing. This count gives them no credit.

| Tight directory, n = 7,…,28 | Fine rows | Scalar products before reuse | Scalar products after grade reuse | Batches of up to 16 | Batches of up to 32 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Before source identifications | 1,922,276 | 449,412,336 | 236,284,088 | 736,271 | 431,508 |
| After exact source identifications | 1,471,360 | 347,914,328 | 226,203,000 | 690,884 | 404,109 |
| After exact identifications, only n = 28 | 90,514 | 22,614,952 | 14,601,064 | 43,002 | 25,050 |

The tighter directory can change shape by block, so count
pages two through nine separately, and include three
copies of page one. The table omits the three root sums,
pool rows, and terminal page. The exact identifications
and shape closure remain premises. The counts model reuse
on that directory and provide a paper estimate of the
batched arithmetic alongside its proposed two-page schedule.
