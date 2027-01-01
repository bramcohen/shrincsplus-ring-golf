# A 288-bit retained walk from aggregate masses alone

At 3ebc95883 bound each partial field at all twenty rates using
only the seven AggData sources. No BinsData traversal is needed
for the bound. This replaces the maxCount calculation in
[FrontCap2752](FrontCap2752.md). The actual walk still needs
its bins and all pointwise comparisons. This is a paper proposal.

## Interface

Use the namespace and opens of Uniform2752RetainedFrontWalk.

~~~lean
open Uniform2752InteriorBandSieveBinsPack

def aggTotal : Nat :=
  ((List.range 3).map fun e =>
    ((List.range 21).map fun c => aggN e c).sum).sum

def massAt (m : Nat) : Nat :=
  sliceN 72 aggTotal (129*m) 129 % (2^72-1)

def levelLimit (i M : Nat) : Nat :=
  ceildiv (2^224 * falling 66 M * Nat.choose (i+29-M) i) (2048^M)

def massLimit (i : Nat) : Nat :=
  ((List.range 30).map fun M =>
    if i ≤ M then levelLimit i M * massAt (M-i) * 109^i else 0).sum

theorem massAt_eq (m : Nat) (hm : m < 34) :
    massAt m = ((List.range 3).map fun e =>
      ((List.range 21).map fun c =>
        ((List.range 129).map fun g => agg m e g c).sum).sum).sum

theorem partial_mass (r : Nat) (hr : r ≤ 66) (caps : List Nat)
    (i : Nat) (hi : i < 30) (j c : Nat) (hc : c < 21) :
    partialRef 29 r caps i j c ≤ massLimit i

theorem read_mass (w r : Nat) (hr : r ≤ 66) (caps : List Nat)
    (i : Nat) (hi : i < 30) (t : Nat) (ht : t < 168)
    (ok : massLimit i < 2^w) :
    fieldAt w (partialW w 29 r caps i) t =
      partialRef 29 r caps i (t / 21) (t % 21)
~~~

## One packed sum

Put B = 2^72. For e < 3 and c < 21, expand aggN by encB_eq,
encW_eq and aggD_ok as in aval_eq. Each field 129m+g holds
agg m e g c by agg_look. Each is below 2^50 by aggD_small.
Add the 63 packings using packR_add. The coefficient at any
position is below 63 times 2^50, hence below B. By field_slice
and field, the selected slice has exactly the 129 coefficients
for size m. By packR_fields it is their polynomial at B.

Reduce modulo B−1. Each power of B becomes one, so the result
is the sum of all coefficients modulo B−1. The entire sum is
below 129 times 63 times 2^50, strictly less than B−1. This
second bound removes the modulus. Exchange the three finite
sums to obtain massAt_eq. This proof uses the original 72-bit
inputs, independently of the proposed wide products.

## Levels without a uniform exponential estimate

For i ≤ M ≤ 29 replace (1) of FrontCap2752 by

    2048^M · a · F(k,l) · 1024^l ≤ F(66,M) · b · d^l

for every l ≤ k. Here F is falling. Initially k = 0 and the
claim follows from F(r,M) ≤ F(66,M) by factorwise monotonicity
of natural subtraction. The same fuel induction applies. For a
recursive call the multipliers obey x ≤ y and
x·(k+1)·1024 ≤ y·d. Apply the former at zero and the latter
to the previous l for the new l+1. Keep b,d positive and
M+k ≤ 29 throughout.

For the evolving level numerator A and denominator D use the
levels identity of FrontCap2752 and cancel the positive b·d^l.
This gives

    2048^M · A ≤ F(66,M) · D · choose(i+l,l).

By symmetry and monotonicity in the upper argument, the last
factor is at most choose(i+29−M,i), since l ≤ k ≤ 29−M.
Multiply by SCALE and round up once. The inequality survives
because D and 2048^M are positive. Hence every level, default
zero and subsequent maximum is bounded by levelLimit i M.

## Count each erasure once

The sum over d < 129 of erasures i d is 109^i. At zero there
is one unit. For the successor expand the two additive folds
and sum over d first. Each predecessor and age has exactly
one target min 128 (d0 + 2^(7−age)), even at saturation.
Thus the old sum is multiplied by 15 + 31 + 63.

Fix i ≤ M and e,c. In bins drop the key and maximum-gap
restrictions by nonnegativity and admit every g. Sum over low
first. For each g,d precisely one low in range 129 satisfies
low = g−d with natural subtraction. In particular every d ≥ g
contributes once at zero. This gives

    ∑ low, bins i M e low c ≤ 109^i · ∑ g, agg (M−i) e g c.

For M < i the bin is zero. For M > 29 the profile is empty.
For the remaining M bound each best entry by levelLimit,
apply the last inequality, include all columns by nonnegativity
and sum over e. Use massAt_eq at M−i. Summing over M proves
partial_mass. Apply partialW_eq and field with this bound at
every index below 168 to get read_mass. The bound concerns one
field, so the width-zero sum of all fields need not fit.

## Replay and use

Run python3 -I -B docs/reduction/scripts/FrontMass2752.py DIR
on the BinSharing2752 input directory. It checks the frozen
manifest and source blobs, reconstructs the packed sum and
compares all 34 residues with direct sums. Output lines give
i, massAt i, massLimit i and bit length with LF. SHA-256
`7dc9d1e88901c669b684d561729023a77b050d699577e13529136eb376ca680a`.

The largest bound is at i = 20 and is below 0.304 times 2^288.
All 30 fit in 287 bits. Use 288 to match the bin field width.
For a cheaper closed check share a literal vector of the thirty
masses proved equal to the map of massAt once, before proving the
thirty bounds. In term_eq change both the walk and its extraction
to width 288. Keep the independent width of the rounded output.
The raw 168-field span falls from 53760 to 48384 bits. Varying
the width per i would take 8207 bits summed over i versus 8640
at fixed 288. Neither change establishes a runtime saving.
