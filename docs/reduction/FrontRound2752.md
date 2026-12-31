# Parallel ceiling division of packed main terms

Combine [FrontMass2752](FrontMass2752.md) at 539aa25c2 with the
post-rounding sums of W21.105 at 0612043c3 on bramcohen/astra-w21-measure. Use width 288 for
both the input and the result. The following arithmetic replaces
per-field division and repacking. The denominator is the same
within a walk, even though the numerators differ.

## Interface

In Uniform2752RetainedFrontMain with its opens at 3ebc95883 use

~~~lean
def stripe (w n : Nat) : Nat :=
  packR (2*w) (fun _ => 2^w-1) n

def roundStripe (w mask a d x : Nat) : Nat :=
  let q := ((x*a) >>> w) &&& mask
  q + (((x + mask - d*q) >>> w) &&& mask)

def roundPairs (w n d p : Nat) : Nat :=
  let mask := stripe w n
  let a := ceildiv (2^w) d
  roundStripe w mask a d (p &&& mask) +
    2^w * roundStripe w mask a d ((p >>> w) &&& mask)

theorem roundPairs_eq (w n d p : Nat) (hw : 0 < w)
    (hd : 0 < d) (hu : d ≤ 2^w) :
    roundPairs w n d p =
      packR w (fun t => ceildiv (fieldAt w p t) d) (2*n)

def roundedWord (i p : Nat) : Nat :=
  let off := 21 * min i CUT
  let len := 168-off
  let d := FAR * NEAR * T^i
  (roundPairs 288 ((len+1)/2) d p % 2^(288*len)) <<< (288*off)
~~~

## Scalar lemma

Set B = 2^w, 0 ≤ x < B, 1 ≤ d ≤ B and a = ⌈B/d⌉.
Let q = ⌊xa/B⌋. Since B ≤ ad < B+d, one has

    x/d ≤ xa/B < x/d + 1.

In particular q lies between floor and ceiling of x/d. If x
is a multiple of d they coincide. Otherwise either q is the
floor and x > dq, or q is the ceiling and x < dq. Thus

    ceildiv x d = q + [x > dq].

For a natural-number proof, qB ≤ xa < (q+1)B gives
xB ≤ xad < (q+1)Bd and qBd ≤ xad ≤ xB+x(d−1) < (x+d)B.
Cancel B to obtain x < dq+d and dq < x+d. This gives the
same two cases without rational division. In particular

    0 ≤ x + B − 1 − dq < 2B

in integers. Its quotient by B is the required indicator.
The order of operations matters. With x=5, d=3 and B=8,
a=3 and q=1 so the correction is one. With x=4, d=5 and B=8,
a=2 and q=1. The correction is zero. Subtracting dq before
adding B−1 in Nat would truncate the negative difference.
For packed inputs such a borrow can also affect another field.

## Two stripes

Treat even and odd fields separately as digits in radix B².
The mask has digit B−1 at each of n positions. Intersecting
p with it gives the even fields, and shifting p right w bits
before intersecting gives the odd fields. To prove this by
bit extensionality, decompose a bit index into 2w·j + r with
r < 2w. The mask bit is true exactly if j < n and r < w.
Use the same decomposition for the high half of a product
by shifting before masking. This masks off all higher input
fields too, so no global hypothesis on p is needed.

Write X for either masked word. The digits of X·a are x·a
since x < B and a ≤ B. Right shift and mask therefore give
the word Q of the scalar q values. Now X + mask has digits
x+B−1 below B², and dQ has digits dq ≤ x+B−1 by the scalar
lemma. Subtraction agrees with digitwise subtraction. To
avoid a separate borrow lemma, add the packed differences
to dQ and apply packR_add, then cancel. Shifting and masking
the differences extracts exactly the correction bits.
Adding to Q gives digits ceildiv x d ≤ x < B. The two parity
results interleave by multiplying the odd result by B and
adding. Induction on n using two packR steps proves the claimed
equality, including n=0.

## Application

For i < 30, d = 91·26^i lies between 91 and 2^288. Take
p = partialW 288 29 r caps29 i and use read_mass for r ≤ 66.
In roundedWord the remainder discards a possible extra field
when len is odd. The shift inserts off leading zeros. Thus
field 21h+c for h < 8 and c < 21 vanishes when h < min i CUT
and otherwise holds exactly the rounded term of mainH at
h−min i CUT and c. This also proves roundedWord is the packing
of these 168 values with no higher digits.

Each result is at most 2^283 because the numerator is below
2^288 and the divisor is at least 32. Summing 30 terms gives
at most 30·2^283 < 2^288 per field. Apply packR_add and field
to any partition of the thirty walks. In particular replace
mainWord and the final extraction width in ReaderFrontBlocks2752
while keeping the same payload values. This preserves all
individual ceilings before addition. No intermediate sum
or quotient is taken across different i.

## Replay

Run scripts/FrontRound2752.py with python3 -I -B on the
FrontMass2752 directory including all twenty original
RetainedFrontMainR sources. It exhausts all four-field
words and denominators at widths 1 through 4. At width 288
it checks boundary words and both endpoints of the integer
preimage of each supplied rounded entry. For positive y
these are (y−1)d+1 and yd. Zero has only preimage zero.
These are synthetic numerator tests, not a recomputation of
the original walk. All 3360 summed entries match mainTab.

There are 24360 active positions including 20240 positive
ones and 12440 field pairs after padding. SHA-256 over the
twenty results in script order, each encoded in 6048 bytes
little endian, is
`41a92f49774c106949b752693ed0f79cc11231cd423eeb5563cac0b854234b2e`.

The 600 calls replace 24360 individual ceilings by 600 shared
reciprocals, two products per parity and masks. The masks
depend only on eight possible lengths. Pilot against scalar
rounding on identical walks before assigning any cost change.
In particular kernel evaluation might duplicate a shared term.

## Direct replay of all 600 walks

The same command also checks RetainedFrontGaps and BinsData0
through BinsData29 against front.tsv. For each original rate
and index reconstruct profilesF at caps29. Compute the terminal
smallLoop quadruple, then evaluate level j directly by the
falling-factor identity in FrontCap2752. For j at or above
max(0,7−i) take the maximum of all remaining levels. This
agrees with levelsTop because the successor ratio

    (i+j+1)·(k−j)·1024 / ((j+1)·d)

is nonincreasing for j < k. Its first factor (i+j+1)/(j+1)
and the nonnegative factor k−j both decrease weakly. Rounding
up preserves the maximum. When k precedes the cutoff, later
levels are the specified zeros.

Use exact-gap matching for i=0 and descending cumulative maxima
otherwise. Accumulate the field vector and the packed products
independently, and require equality before rounding. Compare
both scalar and parallel ceilings against all supplied terms.
This checks the walk given the original bins. It does not verify
the construction of those bins.

All 600 walks agree. The largest input field needs 276 bits.
Of 20240 positive entries, 718 divide exactly and 19522 require
the correction. The synthetic small cases still matter because
an inexact quotient can also need zero correction in general.
SHA-256 over unrounded 288-bit packed words, 6048 little-endian
bytes each in rate then i order, is
`4e63d42fb586eefa0ee0828e3f5f7b20593740c32c49db8b755e5b708925e528`.
