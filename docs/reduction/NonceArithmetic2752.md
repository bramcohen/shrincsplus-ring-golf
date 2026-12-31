# Numerical leaves for the installed population

For 5.1.2.11.1 and 5.5.3.1, the capped multiplicity 15 leaves
11 units in 26. Multiplication by the nonnegative test allowance
preserves this comparison. The larger charge is
(20 + 6) × 119808 = 2396160 + 718848 = 3115008.
At 5.3.2.3 the two projections reduce by the constructor
⟨197, _, 75723, _⟩ of Uniform2752FinalPPoint2752.point2752.

## Row bounds at 5.4

In NonceAtom write A = 131 × 2^121 and
c = floor((2^64 + 130)/131). The spare count is 2^71 c,
so A × atom = 131 c / 2^64 ≤ 1 + 130/2^64 ≤ 1 + 2^(-56).
The same multiplication gives atom / fee ≤
128(1 + 2^(-56))/131 ≤ 63/64 since 131 × 63 − 128 × 64 = 61.
For n ≤ 2A the singleton count hence gives n × atom ≤
2(1 + 2^(-56)). In bucketMoment the exponent is at most
2(1 + 2^(-56))(exp 1 − 1) < 6 using exp 1 < 3.
For a count above 2048, subtracting 6 leaves at least 2042.
The exponential tail costs at most exp(−2042) ≤ 2^(-2042).
This uses the row moment hypothesis. A bound on marginals alone
would not suffice. In offDiag each diagonal guard starts with
i ≠ i and reduces to false. At most 2048 light summands in a
bucket cost at most 2^11 × 2^20 × fee = 2^31 × fee.

The place product is 512 × 992 × 512 × 412 =
107139301376 < 137438953472 = 2^37. The residual catalog factor
384 × 300 × 8 × 131² = 15815577600 is below 2^41.
Including both 121-bit coordinates gives exponent at most
37 + 41 + 242 = 320. For width w, a sector of length n
has sum of earlier positions n(n−1)/2. Thus the three totals are

* 16 × 8 × (2 × 300 + 4 × 10) = 81920
* 32 × 8 × (2 × 136 + 2 × 10 + 2 × 6) = 77824
* 64 × 8 × (2 × 105 + 4 × 6) = 119808

Only one width applies at a test family. Take the maximum.

## Common indices and horizon

At 5.7.2.3.3 uniqueness of f = 12g + j with j < 12
gives g = f/12 and j = f%12 on both sides. Multiplying
the same local ordinal k by stride eight gives the same
offset 8k. Address equality still uses the common seed and
base arguments in NonceBuilder.

At 5.8.1 use 3 + 380721 = 380724 and transitivity with
the keygen call bound. The corresponding budget comparison
uses the lower premise in SecurityBands2752. The padded address
increment 144 × 24 = 3456 = 13 × 256 + 8 × 16 is 0xd80,
hence adding 0x70000 gives 0x70d80. At 5.9.1.2 use the
upper premise from the same band. Natural subtraction is
antitone in the second argument, so Q − 6 ≤ Q − 2 ≤ 2^127,
also at the truncated endpoint.
