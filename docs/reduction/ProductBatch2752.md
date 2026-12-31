# Product by two changes of summation order

**Price change 0 μG.** Retain the S11 cells and fixed d=2.
Replace the per-cell contract equalities by a single convolution
for up to six loads, then transpose the resulting table and
apply the offer weights to up to six splits of the same total.
Neither grouping needs a relaxation of the physical upper bound.

The support restriction is important. At (17,16) merely changing
the cap from nine to eight throughout the state space, chord and
discard test, using the same radius lookup, raises the modeled
fee by about 42.32 μG against 0.81 available. This is a pricing
diagnostic only. Keep cap nine and all original source hypotheses.

## Interface

Use CellCommon of 3390f1aff, the S11 selection from ProductTrades,
the shared edge bank E and the offers and guard identifications in
Uniform2754WorkerThreeColumns. For the supported rows the conclusion
for each cell and j < 11 is the old step_block_j proposition

    checkRange 0 2002 (checkStepAt q u 9 rad quota stateBankCell
      sharedEBank panelOnes panelMask j cur next) = true

with cur, next the adjacent projected pages. Keep the old guard
and well-formedness conclusions, scalar comparisons for k≥9,
radius equalities, G bank proofs and Data assembly. Generate the
new pages by the grouped recurrence, with unsupported rows zero.
No proof of equality at unsupported rows of an old bank is needed
if using the new pages throughout. Keep the independent bounds on
the root readouts. The contract metadata for the **whole** active
domain still follows from P1 of CostTasks. The evaluation only
needs entries requested by terms. As in P4 require successful address
validation for every lookup, including exact match of every index,
and retain the active and shift mask checks for each term.

### Cells as coefficients

Let R=2^144, L=72 and D=R^L. Use disjoint batches of at most six
cells. For a fixed block index j and core (k,x,y,m,role,older)
fix a shape and thus the same group of edges. Only block 1
distinguishes the widths by shape. In a mixed batch compute both
shapes there and take each answer only at its own width. The
support predicate at each j is identical throughout because q≥9.
Every successor address (k+m−a−b,y+b,a,x,older) is independent of
the cell. The choice of quota shift will be made after extraction.

For each edge e pack its successor panels into P_e, one low
72-digit panel per base-D slot. Use checked padded digits ≤ the
corresponding top < 2^76. If reusing other banks, explicitly check
the stronger top bound. Put T_e equal to P_e masked to the low
digit of every slot. This reads the top by padding. Verify once
per edge group that all shift indices i are at most 13 and that
the sum of all weights, including flat terms, is below 2^59.
These are tighter than the metadata alone. Write

    W_e = ∑ (i,p) in shifts(e), p R^(13−i)
    A = ∑ e, total(e) T_e
    F = ∑ e, flat(e) T_e
    Y = ∑ e, P_e W_e.

For **any** degree of Y each shift term contributes at most one
input digit times its weight. By the two bounds each coefficient
is below 2^135. Repeated edges or shift indices count each time.
Thus by induction stripping remainders modulo R the product sum
has exactly its formal coefficients as digits. In particular the
overlap in the discarded low stripe cannot propagate a carry.
For cell t and 0≤r≤50 the coefficient at Lt+13+r reads input
degrees Lt+r+i, all within the same slot since r+i≤63. It is
the requested shifted sum without the flat part. Let J_n denote
the low n ones in base R and M the low 51 full digits repeated
in each slot. Form

    H = ((Y >> (144·13)) AND M) + F J_51.

Each retained digit with the flat part restored is bounded by
the top in A at the same slot, still below 2^135. The windows
therefore do not carry. For shift s≤3 the exact contract is

    (slot_t(A), (slot_t(H) >> (144s)) mod R^48).

This proves the edgesAcc identity by expanding shiftsAcc, then
inducting over the list of edges. It includes groups with no edges.
A shorter-list implementation may sum shifts directly. The
six-cell input uses 62208 bits, with at most another 1872 bits
for the convolution, below 65536. This bounds one natural,
not a process footprint.

### Splits as coefficients

For fixed cell, j,k,d,h,w take all supported splits x+y=d.
By substitution in supportedB, either all d+1 splits occur or
none do. In rawOffers, n=q−k−d−h, maxW=9−k−d−m
and the discard factor uses 2d. No other part distinguishes x
from y. Hence pay and the ordered term list are common, including
every ceiling inside chord and mix. Retain duplicates and preserve
the exceptional (t,l)=(1,0) roles. This equality does **not** hold
for successor indices.

Partition x=0,…,d into consecutive runs of at most six. For each
term address apart from shift gather its projected A and H by
split, in the same D slots as above, now indexed by x within
the run. Keep x and y in each original lookup. Let I repeat a
one in every used slot. With the run's gathered words A_z,H_z,
shift s_z and weight w_z for term z, compute

    U = pay I + ∑ z, w_z A_z
    V = pay I J_48 + ∑ z, w_z ((H_z >> (144s_z)) AND (I (R^48−1))).

To see the scalar slots of U are independent, check once per
offer that pay + 2^135 ∑ w_z < D. Alternatively check the top
separately at each split. For this instance the loose inequality
also follows from q≤27, h≤9, selection coefficients ≤ 2000^27,
radii < 2^256, and at most 28·10·2·2 times the largest quota
length terms. The positive chord and quota fractions are at most
one. Even replacing every summand of pay by
2000^27 · 2^9 · 400^9 · 111^9 · 2^256 · 40^27 · 111^18
before division and rounding leaves ample room. Check the exact
inequality in the validator to avoid relying on such estimates.

Require every slot u of U to satisfy u+2^68<R. Every formal
digit in the corresponding panel of V is at most u, by the
previous top domination, so V gives the exact 48 sums without
carry. The mask never reads into an adjacent slot since 47+3<72.
Distribute projection over the list sum to obtain exactly
stepAccFast at each split. Apply the P4 lookup equality to get
stepAcc. This also works for j=0 where d=0.

### Induction back to the roots

At block 11 compute the guard at (k,d,0,h,w) once per q. Both
the arrivals and guardDen are unchanged by splitting d and by
width. Verify the 49 exact guard inequalities, decreasing lanes
in the weak sense and top < 2^76 on each representative, then
pad. This supplies all guard rows by substitution.

Assume the successor has decreasing padded lanes and top below
2^76. A consecutive window of any padded successor is decreasing
and bounded above by its top. The flat part is constant. Positive
linear combinations and adding the same pay to each lane preserve
both conclusions. Thus the top slot u followed by the 48 pre-round
digits is weakly decreasing. Replace every digit z, including u,
by ceil(z/2^68). Addition of 2^68−1 does not carry by the top
test, and shifting right by 68 and masking to 76 bits within each
144-bit field extracts exactly these rounded digits. They remain
weakly decreasing with top below 2^76. Replicate the top at
0,…,3 and the last panel digit at 52,…,71. This proves all
well-formedness tests and the step inequalities at once. It avoids
enumerating 120 comparisons per row after construction. Use the
checked value of each rounded result in the subsequent induction.
For an externally generated bank verify its equality on all
supported entries before using it as the next input.

To discharge checkRange, fix any rank below 2002. Decode with
the same state bank. If unsupported the test is true. Otherwise
the split is in the unique run for its total and the cell occurs
in one batch. The checked term metadata gives wtOk, and the
projection argument supplies the top and 48 comparisons. Use the
same rank inversion as the previous bank proofs. Do not assume
that sorting tuples gives the bank order. At zero project each
root k=1,…,8 and combine with the existing scalar k≥9 branch.

## Evaluation plan

At each j store projected successor words keyed by rank. Build
the six-cell contracts by disjoint core slices. Reorder these
results once per stage into runs by split, indexed by cell, k,
d, m, role, older and run, **before** looking up any quota shift.
Check exact transposition by projection from the validated core
slots. Cache the new entries across h and w. Do not inline the
transpose under the term loop. Compute rawOffers only once per
(k,d,h,w) per cell and stage. Bound temporary memory by consuming
one batch at a time, appending equality proofs for consecutive
slices via checkRange_join. For a memory failure try three cells
per word and reprice. Do not tie the schedule to a single module
containing all stages.

For reproduction run Uniform2754WorkerThreeColumns.py with --rows
and pass that report as the only argument to scripts/ProductBatch2752.py
using python3 -I -B. The price replay uses all supported states.
The row comparison uses the prior report digest and the independent
fixed-d targets. The scalar roots and radius lookup are inputs.
It does not certify the metadata, rank decoding, physical reduction
or Lean costs.

| Work | Single | Grouped |
|---|---:|---:|
| Guard rows | 66033 | 13566 |
| Step offers | 376365 | 121539 |
| Weighted terms | 4572309 | 1885129 |
| Demanded contracts including shift | 844460 | 132028 |
| Edge visits | 9049888 | 1414286 |
| Shift contributions before convolution | 65600013 | 10246191 |

The single column already omits unused contracts. In the grouped
column one edge uses one convolution regardless of shift count.
The single count is a logical count for these inputs. The measured
kernel jobs used dense banks. Compare on the same set of 33 cells.

## Time flag PB, high proof and integration risk

Replace the cell part of NonceTimeGate at 60eb660de. Never stack
its P1–6 time targets on these numbers. Partition the 589 retained
jobs by the Cell prefix with a numeric load and width. Their
CPU seconds are 55749.16 for Step excluding StepG, 17238.08
for StepG, 1914.59 for other such cell jobs and 8930.18 for
the remainder. Keep the last two unchanged. Allocate 20% of
StepG for the guard representatives, shared setup and radius
proofs assuming well-formedness by induction. Charge an extra
3000 CPU s for gathering, dispatch and adapters, about 3.55 ms
per old demanded contract. For the remaining steps assume half
the old time was contract work, a quarter offers and a quarter
weighted terms. If a grouped contract costs a times a single
contract and a grouped term costs b times a single term, use

    G1 = 8930.18 + 1914.59 + 0.20·17238.08 + 3000
         + 55749.16·(0.50 a·132028/844460
                     + 0.25·121539/376365
                     + 0.25 b·1885129/4572309).

| a | b | G1 CPU s rounded up | Room vs partial allowance 42432.98 s, rounded down |
|---:|---:|---:|---:|
| 1.5 | 1 | 34077 | 8356 |
| 2 | 1 | 36256 | 6177 |
| 2 | 1.5 | 39129 | 3304 |
| 3 | 1 | 40614 | 1819 |
| 3 | 2 | 46360 | −3927 |

These are sensitivities, not timing evidence. The 39129 scenario
saves about 44703 CPU s, still short of a comfortable gate.
The model is particularly exposed to the cost of long products,
memory sharing of the wider banks, the transpose and compilation
of projections. The replacement for failed ScalarCellsC, missing
suppliers and any uncovered replay still have to fit. Test one
whole high-load batch including j=3 and guard first. Measure the
three components separately and compare to the same old cells,
including time to build projected banks. If multiplication is
expensive test the same wide words with sums of shifted inputs.

## Source flag PB replacing SS1

Budget 1600000 B for the complete post-bundle replacement step
family. Allow 12000 private checks at 80 B each including their
references, 320000 B shared lemmas and 320000 B for interfaces,
range joins, imports, cut lengths, options and axiom reports.
For scale, at 64 cores, 32 offers and 32 guard representatives
per slice, the aggregate streams need 2063, 3799 and 424 slices
respectively before per-stage clipping. Allow 844460 projections
at 256 per slice for another 3299. This leaves 2415 slices
for fragmentation and heavier rows. The short declarations
require local aliases and regular cut generation. Count every
new helper and transpose declaration against this budget even
if placed outside Step. Keep Defs and Scalar estimates separate.
If the budget holds, 3476094−1600000 saves 1876094 B against
post-S11, or **312094 B more** than SS1. This is a sizing target,
not generated source. Include additional split costs if the
wide words require smaller slices.

## Replayed totals

For the full 84 rows, including the other 51 literal choices,
the mean, fee and fixed-d diagonal rounded upwards to nine
places are respectively 28079.496725589, 9623.986783155 and
7034.283003746 μG before external adjustments. Use the same
reserves as ProductTrades. Each live cell is checked against
the exact rational triple (m,f,4h/7) in the Targets script.
I also ran a version with ordinary split sums after the grouped
cell convolution. Both methods must return the same report,
with SHA256 including line feeds
cc59aeb3d388628db85c4b7266b159f800ba74044df29ae0064fe7f7dc2943b7.

## Coverage correction after timing audit

The table models only the 589 surviving historical jobs plus
the stated 3000 s allowance. As identified by astra-w22, only
**32** cells have Step and StepG timings. Cell10_16 has Data
at 9.55 CPU s alone. All 33 cells are included in the arithmetic
replay and operation ratios. A missing observation cannot be
priced at zero for a full plan.

For a sensitivity correction add one average cell after removing
the common work, gathering allowance and observed Data10_16. That
is, for unrounded table estimate X add

    (X − 8930.18 − 3000 − 9.55) / 32.

This includes another average Data as a small reserve. The five
rows now give 34769, 37016, **39979**, 41510 and 47436 CPU s
respectively, rounded upward. For a=2 and b=1.5 this leaves about
2454 CPU s before the other omissions listed above. The missing
ScalarCellsC replacement is separate. This correction supersedes
using the 589-job estimates as the complete Product forecast.
