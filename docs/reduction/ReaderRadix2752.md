# A single change of radix between Product stages six and five

W21.100 refines W21.84. Use 128-bit digits at the guard and
stages 10 through 6. Widen the saved stage 6 panels once,
then use 142 bits for stages 5 through 0 as before. Keep
all 19 width-16 cells and the 14 low slots used for width
32 in the same order. There is no change to the stage 4
cache format. Use both radix-specific edge polynomials from
the same checked edge lists. The logical 144-bit format,
proof targets and price denominators stay fixed.

## Induction

Let B be 128 or 142 and R = 2^B. Strengthen the top and
lane bounds to less than 2^(B−68). The terminal fee check
gives 42 bits, adequate for B = 128. Every edge weight sum
is below 2^59. Thus every convolution coefficient and
both dense digits are below 2^(B−9) by multiplication,
including the discarded positions. As in ReaderCombined2752,
use the dominance and shift conditions before adding the
flat digit. Each corrected panel coefficient is bounded by
the corresponding top. The existing coarse scalar bound
pay + 2^135 times the sum of schedule weights less than R²
is still sufficient. Check it in the smaller radix as well.

In a split subtotal with formal scalar u < R², a panel of
51 coefficients each bounded by u occupies at most
(R+1)(R^51−1). This follows from the geometric sum and
u ≤ R²−1, with equality allowed in this estimate.
Adding three masked
48-digit panels still gives less than R^53 since R ≥ 4.
Keep the top at offset 53 and stride 55. The scalar
projection recovers u before the final width test. For
u + 2^68 < R all desired sums plus rounding bias fit one
digit and the next top is below 2^(B−68). The low-bit mask
after the right shift has B−68 bits per digit. This proves
the same decreasing panel invariant at the next stage.
Use this exact width test even when replay found a smaller
maximum. The strengthened coarse inequality and final test
are proof obligations, never hypotheses inferred from timing.

## Six masks at the boundary

Use these local interfaces alongside stridePanel in
ReaderStride2752.

~~~lean
def gapPos (j i : ℕ) : ℕ :=
  128*i + 14*((i / 2^j) * 2^j)

def gapWord (j : ℕ) (v : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range 64, v i * 2^(gapPos j i)

def gapMask (j p : ℕ) : ℕ :=
  gapWord (j+1) (fun i =>
    if i / 2^j % 2 = p then 2^60 - 1 else 0)

def gapStep (j z : ℕ) : ℕ :=
  (z &&& gapMask j 0) + ((z &&& gapMask j 1) <<< (14 * 2^j))

theorem gapStep_eq (j : ℕ) (v : ℕ → ℕ)
    (hv : ∀ i < 64, v i < 2^60) :
    gapStep j (gapWord (j+1) v) = gapWord j v

theorem widen_eq (v : ℕ → ℕ) (hv : ∀ i < 64, v i < 2^60) :
    [5,4,3,2,1,0].foldl (fun z j => gapStep j z)
      (stridePanel v 128 64) = stridePanel v 142 64
~~~

For each fixed j the quotient part of gapPos is
nondecreasing, hence neighboring positions increase by
at least 128. Each summand's bits lie within the 60-bit
interval starting at its position. Prove by induction on
the number of summed fields that the bit at a position
belongs to the unique covering interval, or is zero
outside. In the successor step the earlier sum is below
2 to the start of the new interval, by the previous bit
description and the spacing. Thus adding the next field
preserves earlier bits and appends exactly that field.

This gives the mask identity by testing individual bits.
Write i / 2^j = 2q + p with p < 2. Then
gapPos j i = gapPos (j+1) i + 14·p·2^j. The two masks
partition the fields by p. Move the second by the indicated
distance. Their destination intervals are disjoint by the
same spacing proof. Adding the two masked pieces therefore
proves gapStep_eq. For i < 64 the positions at j = 6 and
j = 0 are 128i and 142i, respectively. Six applications
yield widen_eq. All four repeated top digits and twelve
last-lane copies satisfy the same bound. The separate scalar
top remains unchanged.

## Reproduction and sensitivity

Start from nineteen.py and the Product rows used for
ReaderNineteen2752.

~~~sh
python3 -I -B docs/reduction/scripts/ReaderRadix2752.py < "$scratch/nineteen.py" > "$scratch/radix.py"
python3 -I -B "$scratch/radix.py" "$rows"
~~~

The low-radix pass has 104394 edge visits in 9313
contractions, or 1983486 cell slots. The largest observed
unrounded scalar used 127 bits. The maximum convolution
length within this pass was 157258 bits. Widening converts
20900 saved panels, checking the six masks against direct
digit expansion on every panel.

For pricing keep the fixed visit term of W21.84 unchanged.
If the remaining variable half of the original PC contraction
cost scales linearly with cell slots times digit width, the
gross relief is

    (5372.37 / 2) · (1983486 / 4737176) · (14 / 142)
      = 110.888173 CPU seconds.

Reserve 60.888173 seconds for repacking, two encodings,
proofs and other nonlinear work. Net sensitivity −50 CPU
seconds at +16000 B and zero μG. No additional discount for
the second pass, guard or launches. At zero displacement
the overhead is a cost. Keep the 142-bit fallback until
a kernel pilot measures both arithmetic and boundary cost.

All 33 Product rows and exact targets agree. The totals
over 84 rows are 28079.496725589, 9623.986783155 and
7034.283003746 μG. SHA-256 of radix.py and its report
with LF respectively

~~~
ddbd07f8e5038e99d335b11943b3ac75fc005be7ea1ff3c5605bc46d267d1ed9
3dffcb5a6a3d20d4bff1b6df84aa28d08aab4975c7835a8f079b8bc04c1e31b4
~~~
