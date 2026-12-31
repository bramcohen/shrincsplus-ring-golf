# Short lists for later donor proposals

Extend [LaterPolynomial](LaterPolynomial2752.md) at e6a868c7d.
Keep the unrounded numerator h from laterFee. For every nonempty
prescription J in the full expansion at coverage c, define

    v(J) = ∑ over K of a(K) 65536^(4−|K|) n(K,J) ∏ᵢ∈K U(i)
    g(J) = ∏ᵢ∈J U(i) shape(i)
    f(J) = root(ceil(ceil(v(J)/g(J)) 2^(45 |J|) / h), |J|).

Use lists of class indices including repetitions. Here n(K,J)
is the multiplicity in parts for exactly J, zero if absent.
The enumeration chooses a number for each run of equal widths,
and this vector is recovered by counting occurrences in J. Thus
the first matching entry suffices. All U and shape entries are
positive. The two direct terms alone give h positive. Keep both
ceilings, in their indicated order. At fixed degree the root of
the maximum equals the maximum of the roots by monotonicity of
multiplication, ceiling and the least positive integer root.

At each of the 10,134 actual rows choose one maximizer of the
inner ratio rounded up in each degree, then one overall maximizer
of the root. Group these overall witnesses by coverage. A maximum
over the retained prescriptions is bounded by the original maximum
since the retained set is a subset. Conversely it contains the
chosen maximizer for that row. The same two inequalities apply if
additional valid prescriptions are kept. This is a finite proposal
rule, with no universal claim about different U. Across the eleven
coverages the union of the lists contains 16 prescriptions.

In Uniform2752RetainedFeeWord use

```lean
def priceRow (c : Nat) (J : List Nat) : List (List Nat × Nat)
def donorScale (P : Nat → Nat) (t : Nat) : Nat
def donorWord (P : Nat → Nat) (fees e j : Nat) (b : Bool) : Nat
```

Precompute priceRow for each of the chosen J, and for the empty
prescription giving the original row. Use the exact same coverage
lookup. Pack each computed maximum in 27 bits by increasing t
starting at j+1. All fit by finite replay. Feed this word directly
to Uniform2752DonorScale.field. Preserve every earlier field and
both singleton rules, zero dates at j, and the original zero word
for unsupported branches. Keep the consumer's checks against
all prescribed subsets. A short list is used only in generating
the candidate, never in validating it. An independent integer
replay compares the eight fields per later slot, or 81,072 fields
total, against the original donor table at 1db8df402.

Run `python3 -I -B docs/reduction/scripts/DonorMaximum2752.py SRC`
on the original src tree at 1db8df402. The first line is
`10134 0 16`. The remaining lines give all eleven witness lists.
