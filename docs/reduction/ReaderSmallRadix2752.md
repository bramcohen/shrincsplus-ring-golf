# W19.57 Check SmallReplay in narrower signed fields

Retain the original 256-bit statement, including Profile.unique and
recover. Change only the equality check that supplies replay in
Uniform2754SmallPlane at 315d20a4c. Use 128 bits per coefficient
for s < 4 and 160 for s = 4,5. This works independently of whether
the sparse or grouped moment evaluations are used.

For each slot take its four 18-bit parts a,v,c,d and signed weight h.
Let P(T) be the sum of h(a+vT)^k(c+dT)^m over all slots, and Q(T)
the polynomial with coefficients Series.low s k m i for i ≤ k+m.
By expanding signed and term, P at 2^256 is evalPlane, including
the zero slot whose weight vanishes. By lift and totalNeq, Q there
is the original target. For B equal to the new radix, prove P(B)=Q(B)
by the existing finite check with the multipliers and lift base
changed together. Require the original bounded check, or derive
it from the stronger target bound below.

## Signed uniqueness argument

The general lemma over integers, with no polynomial library required, is

    theorem signedDigits (B : ℤ) (hB : 1 < B) (n : ℕ) (f : ℕ → ℤ)
        (hf : ∀ i < n, |f i| < B)
        (hz : (∑ i ∈ Finset.range n, f i * B^i) = 0) :
        ∀ i < n, f i = 0

Induct on n generalizing f. The empty case is immediate. Split off
index zero in the successor and factor B from the rest. Thus f 0 is
a multiple of B. Its strict absolute bound forces zero since every
nonzero integer multiple has absolute value at least B. Cancel the
nonzero B and apply induction to i ↦ f (i+1). The strict inequality
is essential, since coefficients B and −1 evaluate to zero.

Take U ≥ 1 bounding both a+v and c+d at every slot, and H bounding
the sum of absolute weights. Each unsigned row polynomial has
nonnegative integer coefficients by multiplication. Their sum is
its value at one, at most U^(k+m) ≤ U^8. Thus every coefficient
of P has absolute value at most H·U^8 by the triangle inequality.
Check H·U^8 < B/2, and every target digit below B/2. Apply signedDigits
with n=k+m+1 and f the coefficient difference P−Q. Every difference
vanishes, hence equality holds at 2^256 as required. An elementary
coefficient construction starts with [1] and multiplies by each
linear factor using newᵢ = a·oldᵢ + v·oldᵢ₋₁, with out-of-range
entries zero. This preserves the evaluation identity by shifting the
second sum, multiplies the sum at one by a+v, and raises the degree
bound by one. The same induction handles the c,d factors.

## Finite checks and scope

Compute the maximum U and sum H from the actual slots once per
table, before any grouping. Verify the following upper bounds and
their product inequality in the kernel. The last two columns are
bit lengths from the pilot, with peak denoting the largest target
coefficient over the table.

| s | Width | U | H | peak bits | H·U^8 + peak bits |
|---|---:|---:|---:|---:|---:|
| 0 | 128 | 4080 | 4080 | 102 | 108 |
| 1 | 128 | 6120 | 4080 | 104 | 113 |
| 2 | 128 | 12240 | 4080 | 111 | 121 |
| 3 | 128 | 18360 | 4080 | 117 | 126 |
| 4 | 160 | 138720 | 23120 | 145 | 152 |
| 5 | 160 | 194400 | 32400 | 149 | 156 |

Run python3 -I -B docs/reduction/scripts/ReaderSmallRadix2752.py.
All 270 reduced evaluations agree with the independently decoded
SmallSeed targets. Their indexed SHA256 is
33a0f4fa546958f5e4ef03e888a3cc736beec665cfb11f48f02abcf4945da5d9.
If combined with W19.55–56, apply those identities at B, with the
bound still checked on the original slots. Reserve +15000 B for
the generic coefficient argument, bridge and checks. Model 0 μG
and no CPU credit until a paired queue run includes the one-time
bounds, generation, kernel time, peak memory and axiom prints.
