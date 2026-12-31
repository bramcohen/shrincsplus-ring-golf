# Shared stream reader for the remaining two small tables

Use the 027fe2d842 WarmPolicyData2752 and Alias29HeaderTickets.
The frozen charges are 23319 and 17155 B. Treat these trials as
alternatives to W19.50 and W19.59. Keep the codec charge in Front.
The policy data originally imports only Init. The new import through
ImageStreamCodec2752 changes its dependency cost, so require a timing
and memory comparison before integration.

## Warm policy

Each of the 312 plane naturals fits in 13 bytes. For each of the 747
arguments to expand, take the least number k of bytes representing it,
including k = 0 for zero. Store the list of lengths as one byte per
element, since the maximum k is 165. Their sum is 7822. Concatenate
the little-endian representations in order and encode the planes,
lengths and arguments as three independent streams. Intended interface

```lean
namespace WarmPolicyData2752
def planes : Array Nat
def data : Array Nat
end WarmPolicyData2752
```

The cursor before record j is the sum of the preceding lengths.
Initially both are zero. Reading k bytes advances that sum by k and
restores the argument by base-256 division with remainder. At k zero
the empty sum returns zero without moving the cursor. The former
expand is applied to the recovered argument, so the array at j agrees
even for an empty argument between two nonempty ones. Keep the original
policy and checked theorem. This is an alternative to the printable
tokens of ReaderWarmTokens2752 at 03bd5b12f.

## Header tilt columns

In Alias29.Header.Price keep tilt, computed, ticket, checks, high, low
and the 63 certificates. Order tilt and computed before rates as in
ReaderHeaderRates2752 at 52b8fc04a. Use this interface

```lean
private def restoreTilts (ds : List Nat) : List Nat
def tilts : List ℕ
def rates : List (List ℕ)
theorem cert16 : computed 16 = rates.getD 16 []
theorem cert78 : computed 78 = rates.getD 78 []
```

For each of 63 tilt words in q order write its 49 digits in base 512.
All higher digits vanish by the checked bound 2^441. For digit j of
row i subtract digit j of row i−1 modulo 512, using zero before row
zero. Encode these differences in 3087 little-endian two-byte cells.
One ImageStreamCodec2752 stream costs 1613 B. To restore, add each
difference to the matching digit of the last completed word and reduce
modulo 512 before shifting into the new word. Do not add differences
as a single packed integer. A carry from position zero would corrupt
the next digit when the old digit is 511 and the difference is one.

Induct on the number of completed rows. The zero predecessor is the
initial state. For fixed j the sum modulo 512 is the original digit
by additive cancellation. The digits are below 512, so summing their
shifts repacks the row with no carries, establishing the next state.
In particular the unused fiftieth digit remains zero. For rates use
16 zero triples, computed q on 16 through 78, and the three avoid
values for 79 through 98 in order of widths 16, 32, 64. These cases
partition the 99 original indices, and the fallback is still zero.
Materialize each list with eval% and retain every original proof by
kernel reduction. Keep the original declarations usable by both
HeaderAll and HeaderBill.
