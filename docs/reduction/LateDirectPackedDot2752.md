# RP-2. Exact grouped dot checks and their cost

The coefficient-key sharing removes repeated
coefficient formation. It leaves the value
lookups and arithmetic in each actual row.
On the earlier shaped domains for degrees
7 through 28, summing the grouped low
position bounds gives

| Part | Maximum candidate products |
| --- | ---: |
| Three opening roots | 548,568 |
| Three block-one pages | 5,841,840 |
| Eight shared nonterminal suffix pages | 557,169,536 |
| Total | 563,559,944 |

These are sums of upper position counts,
before zeros and the newer tighter shape.
For a suffix or block-one row the count is
4 times the sum of j+1 from k through
min(10,n−x). The factors are two raised
tags and two output bits. For an opening
root use the finer s ≤ min(10,j) fine
range and the pooled destinations once.
The counts exclude coefficient generation,
the high calculation, and kernel reduction.
They give no measured running time.

## Packing the exact natural dot products

A quotient row ultimately compares
a common denominator times the candidate
tick with a nonnegative integer dot
product and its integer constant. For
a group of m positive or zero coefficients
let x_i be the successor ticks and a_i
the corresponding numerator coefficients.
For m > 0 take a natural base B satisfying

    B > m · max_i x_i · max_i a_i.

Pack the ticks in order and the coefficients
in reverse order:

    X = Σ_i x_i B^i,    A = Σ_i a_i B^(m−1−i).

Expand X·A by distributivity. Its
coefficient at exponent m−1 is exactly
Σ_i x_i a_i. Every exponent has at most m
terms, each at most the product of the
two coordinate maxima. All coefficients
are strictly below B. Thus none carries
into a neighboring digit, and the dot
product is (X·A / B^(m−1)) mod B.
An empty group contributes zero directly.

The same reversed coefficient word can
serve every row with that coefficient key.
For a fixed U of supported tick magnitudes
and coefficient bound W, it suffices to
check a power-of-two base from their bit
lengths and the group length. Verify the
bounds before decoding. The proof uses
only natural arithmetic and the established
positive coefficient expansion. Dividing
a packed word or accepting its claimed
digit without the no-carry bound would
leave a gap.

Checking short chunks independently and
summing the decoded dots is still exact.
It lets a pilot trade input packing work
against the size of one multiplication
and the retained coefficient words. The
candidate base, chunk sizes, and proof
reuse need a kernel control. Compared
with direct arithmetic, this still reads
every active successor tick. Its benefit
depends on actual sparsity and the cost
of checking grouped dot products. It
claims no change to the proof budget or
size before that comparison.
