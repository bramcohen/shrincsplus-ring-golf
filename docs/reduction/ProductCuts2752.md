# Scalar cuts and the aligned branch

Base 9b5586cc323edc13f7acf9ece4db75b94dcc9767. All estimates below
are for the existing Columns allocation.

## First fallback for the scalar memory failures

Cost **0 μG**. Remove the five eight-cell compilation units from the
critical path. Keep each as an import-only dispatcher over its eight
separate cell proofs. The scalar continuation, the radius at every
index and all statements are unchanged. This addresses peak memory,
with no serial time saving assumed. Start with 26 at width 16 and
27 at width 16, the last cells in C and E. Split the largest cell
proofs again at block boundaries. In particular the failed C checks
on lines 6108, 6111 and 6114 occur in the q=26 cell.

For a fixed block b, width u, load q and adjacent tables X and Y,
let p = checkRowStep fullLow u b q X Y. The required proposition
is (List.range (q+1)).all p = true. For a sequence of increasing
cuts starting at zero and ending at q+1, certify each half-open
interval [a,c) using CellCommon.checkRange a c p. Its local tests
are p (a+d) at d<c-a, so adjacent intervals have no shared row.
Induction using checkRange_join gives checkRange 0 (q+1) p = true.
Apply checkRange_zero at each index from List.mem_range and then
List.all_eq_true. The exact bridge type is

    {p : ℕ → Bool} {n : ℕ} →
      CellCommon.checkRange 0 n p = true → (List.range n).all p = true

The block statements thus imply precisely the original premises of
cellScalar_of_parts. In particular no candidate generator or numerical
approximation can discharge a proof obligation. Smaller modules keep
earlier cell declarations out of the expensive checks' environments.

## Aligned dependency

Both security roots reach SmallPanelComplete solely through
FinalPCellDiagAlignedMain. Deleting this edge in the static graph
removes all 110 ChainBins entries in the capsplit3 report, 14,602
serial seconds. This is conditional on specializing the assembly
to the empty aligned set. The general theorem for arbitrary aligned
sets consumes allPages, so simply deleting its import is invalid.
For A empty each aligned branch has a proof of membership in the
empty set, hence follows by elimination. No rate changes. Other
ChainBins definitions such as retained and Group.pool remain needed.

## A failed shortcut

Applying the existing first-discard price already at active count 9
instead of 10 in the single q=16, u=16 replay raises weighted fee
by 28.216727 μG. Dropping entrant count 4 alone raises it by
42.706586 μG. The original recurrence reproduced all three targets
exactly. Either change on its own exceeds the 0.808046 μG available
under the current fee ceiling. This rules out those isolated changes,
without excluding a different payment or compensating savings.

Pilot output for tags 26_16 and 27_16 contains ten modules. SHA256
over lexicographically sorted module name, NUL, source triples is
`a720da191c3878c9463ccf2e01c27fc01a617094622be7dcee2cd1281d55d1d4`.
The row cuts are 2, 5, 9, 15 and q+1. Each cell separates the
continuation and seed, blocks 0–3, 4–7, 8–10, and final assembly.

Full generation with argument all gives 89 modules, with SHA256
`47e00bee574d5fd891436ab79e0aa93f7fb93aa81a77ec6f3b0a71e9d8885166`
under the same convention. An independent source comparison checked
that all 717 public theorem names and statements, all 40 valT
definitions and the ten pilot modules match exactly. Loads below
18 keep whole blocks. Loads 18 and higher use the five cuts, adding
1,045 private interval checks. Loads 22 and higher split the cell
across five modules. The five old module names remain dispatchers.

## Removing the timed ChainBins dependency without a new hypothesis

Use the existing scalar cell to cover membership in A, so the
general proof still works for an arbitrary A. For each (k,i) let
d = Reentry.ScalarCell.scalarCell k i. Put

    M k i = repairRate k i + Load.unitCap k * d.meanRoot
    F k i = repairRate k i + Load.unitCap k * d.feeRoot
    H k i = Load.unitCap k * d.diagRoot.

Then tableRead Load.linearFee k i ≤ M k i,
tableRead Draw2754P.trueDirectFee k i ≤ F k i, and
rd k i Draw2754P.ordDiag ≤ H k i are d.bounds.1, d.bounds.2.1,
and d.bounds.2.2 respectively. In each store assembly take these
quotes in the positive branches of the three dependent conditionals.
The negative branches still use the supplied cell's bounds. This
proves the three new table inequalities by cases on membership.
At A = ∅, dif_neg eliminates the new quotes identically, proving
pointwise equality with the previous formulas. In particular the
weighted cost change is exactly 0 μG in all three columns. No claim
of unchanged prices for nonempty A is intended.

Keep the old general AssemblyStore and its legacy loose-fee consumer
intact. Use a separate scalar store namespace for the LP route
and change the B, C, V positive branches together. The original
literal certificate is already required for the other 51 cells.
This avoids assuming a receipt for any of the old aligned pages.

The static traversal on the base plus both changes drops 950 names
and adds 86, of which 84 are split cells. The reachable ChainBins
count falls from 245 to 38, with zero of the 110 timed ones left.
The only dropped Uniform2752 modules are FinalPCellDiagAligned,
FinalPCellDiagAlignedMain and FinalPProductAssemblyStore. The old
loose-fee Store remains independently available. The theorem
quotes_empty exposes all three negative branches together.

## Contract before maximizing over w

Cost 0 μG, same tables, same selected_exactRad_le statement.
The old check took a separate maximum over w for each survivor
index. The physical statement has a single w for the entire sum.
At q,u,b,k let N=q−k, p=num u b, d=den u b and
D=d^N 111^N yCommonDen(u,b,q,k). Precompute once per row

    F[m] = ∑_{z=0}^q yInt(fullLow,u,b,q,k,m,z) T[b+1,z]

for m=0 through N. For each w=0 through N check just

    ∑_{i=0}^w ∑_{j=0}^{N−w} selPairInt(p,d,N,w,i,j) F[i+j]
      ≤ T[b,k] D.

This expression equals the scanned selected value times
d^N 100^w 111^(N−w) yCommonDen(u,b,q,k) 2^244.
Indeed i+j≤N, so the array read is exact. The existing
yInt_div_eq and exactRad_eq_sum_q give the radius with denominator
yCommonDen times 2^244. The identity selPairInt_eq gives the two
selection coefficients after the remaining denominator is cleared.
Distribute multiplication over the two sums. Dividing the right
side by this same positive factor gives T[b,k] (111/100)^w / 2^244,
as required. The check is sufficient even for tables on which
the former stronger check would fail.

For previously certified inputs, group terms by i+j=m, interchange
the finite sums, and majorize each survivor coefficient by its old
maximum. All T are natural numbers. Thus every formerly accepted
row passes. This argument is one-way and makes no change to the
numerator, denominator, radii, root or guard conventions.

Across the 40 cells and 11 blocks, the old loops have 76,251,296
selector equality tests and 26,936,019 selector-matrix products.
The new loops have 1,757,371 survivor products and 4,067,228
selector pairs. For each k these counts are respectively
(N+1) P, (N+1)^2(q+1), (N+1)(q+1), P with
P = sum over w of (w+1)(N−w+1). These are operation counts.
Kernel time and peak memory require queue measurements.

## Word comparisons for the Product panels

Cost 0 μG. Preserve the original scalar top check, all offer and
contract checks, the 48-lane inequalities and the complete padding
and monotonicity conclusions. Replace the per-lane loops in
checkStepFast and checkWellFormedAt by the following sufficient
integer tests. No subtraction in these tests is signed.

Set R=2^144. Write d(x,i)=floor(x/R^i) mod R. Let keep(n,b,x)
mask x by the word with n copies of 2^b−1 in base R, for b≤144.
Then d(keep(n,b,x),i) = d(x,i) mod 2^b for i<n. Indeed right
shift distributes over bitwise and, and masking the low 144 bits
of the repeated word leaves exactly the single mask. The masks at
widths b and 144 are nested.

To show d(x,i)≤d(y,i) simultaneously for i<n, require x≤y and
both x and y−x to equal their own keep(n,143,·). Each digit of
each addend is then less than R/2. Induct on i. At the low digit
the sum is less than R, hence no carry. On division by R the
quotient of the sum is the sum of the quotients. The induction
hypothesis applies to the remaining digits. This proves the desired
inequalities even for equality and zero. Call this test lanesLE n x y.

For a step take x=ap.2 and y=2^68 keep(48,76,tp.2 >>> 576).
Each clipped digit times 2^68 is below R. The same quotient induction
therefore gives d(y,i) = 2^68 (d(tp.2,i+4) mod 2^76).
This is at most 2^68 pairLane(tp,i+1). Thus lanesLE 48 x y
implies the entire former list test. The original replay's largest
accumulator has 142 bits, below the new 143-bit guard. The rounded
difference per lane lies in [0,2^68). The test can reject other
valid inputs, but cannot accept an invalid lane.

For well-formedness put x=tp.2. Check lanesLE 72 (x >>> 144) x,
tp.1<R, d(x,0)=tp.1, d(x,3)=tp.1 and d(x,51)=d(x,71).
The sequence decreases weakly through index 72. By squeezing
between the equal endpoints all four low padding positions equal
tp.1, and positions 51 through 71 equal lane 48. For 4≤i≤51 the
padding equation is the definition of pairLane. Adjacent comparisons
starting at index 3 give precisely the 48 required inequalities.
These sufficient tests eliminate 120 field tests per supported
well-formedness row and 48 per supported fast step, replacing them
with a fixed number of word operations and four endpoint reads.
