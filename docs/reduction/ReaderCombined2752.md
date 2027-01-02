# Combined Product arithmetic and declaration budget

Trade PC replaces the PB step family at 0 μG. Target
1553680 B including all helper allowances below, 46320 B
less than the original PB target of 1600000 B. No extra
measured CPU saving. Integration risk is high. Keep the
pending radius, scalar, metadata and physical obligations.

## Composition

Start at ReaderWidth2752, RS and PW, using the seven-cell and
eight-split layout with R = 2^142. Include ReaderGuard2752 RG,
ReaderOffer2752 PO, NonceProductDense2752 PD at 0e28f3032 and
BatchLateMask2752 at fcf786bb8. The combined checker has the
same public conclusion checkStepAt as in ReaderWidth2752 and
the same 144-bit logical banks as in ReaderStride2752.

* Build the common guard for each q,k,d,h,w by RG. The rounded
  values fit 42 bits by the fee check. Check decreasing order
  and pad with the same top and last value as RS.
* Given a validated successor, each cell top is below 2^74.
  PD packs these in even positions. Multiplication by v+Rf
  contributes v times the top to that even digit and f times
  the top to the following one. The sum of total weights is
  below 2^59 and 0 ≤ f ≤ v. Each result is below 2^133, so
  neither sum carries. Get A,F by two projections. Omit only
  zero shift polynomials from the large convolution. Keep their
  PD contributions and the same successor checks. RS proves
  that the low 51 desired coefficients after shifting by 13
  digits have no contamination from the next cell. Broadcast
  F after projection. Each digit of H including F is at most A.
* At stage 4 keep the pair of the dense top-and-flat result
  and the shifted convolution at each address. Projection is
  deterministic on this pair. PW identifies both inputs for
  the second width. Always preserve the cell order in the pair.
* PO yields the original pay and ordered list before merging.
  Merge integer weights on exactly the Fuse keys. Keep the
  bound pay + 2^135 ∑ weights < R². For the eight-split pass
  gather H + A R^53 with stride 55 and form four subtotals
  by shift. Include pay only in subtotal zero. Keep all of
  subtotal zero and take the two top digits and the low
  shifted 48 digits of each positive-shift subtotal. Indeed
  for formal scalar u < R² the combined low part is at most
  (R+1)(R^51−1) + 3R^48 < R^53 even before any one-digit
  check. Thus the full two-digit quotient gives exactly u.
  After u + 2^68 < R, no formal panel coefficient can carry
  because each is at most u. This recovers the 48 desired
  sums for RS rounding and the next step of induction.

The check of successor support remains separate from equality
of packed results. A zero coefficient does not discharge an
address premise. Caches must retain the same q,u and stage
where required by each proof.

## Reproduction

From the repository root with the PB revision, a scratch
directory and the original WorkerThreeColumns report available

```sh
git show 1ae4bcd6d:docs/reduction/scripts/ProductBatch2752.py |
  python3 -I -B docs/reduction/scripts/ReaderStride2752.py |
  python3 -I -B docs/reduction/scripts/ReaderWidth2752.py |
  python3 -I -B docs/reduction/scripts/ReaderCombined2752.py > "$scratch/combined.py"
python3 -I -B "$scratch/combined.py" "$rows"
python3 -I -B docs/reduction/scripts/ReaderSlices2752.py
```

Generated replay digest
`464dfee66a35f9fb03f5348c218b47d72180c7615d05edf9a8b888b7e79f2c47`.
Report digest with LF
`2372e4488ad64a9e3c1bee9cb54ef25cb1fdad9799069d29c05a5fb673a87f61`.
All 33 original rows and exact targets passed. The 84-row
totals are 28079.496725589, 9623.986783155 and 7034.283003746
μG, rounded up as in PB. Of 822160 edge visits 251574 have
zero polynomial. There are 41191 nonzero positive-shift
subtotals and 1324128 merged terms. The 4200 stage 4 lookups
on the second width hit the paired cache. This run used
61.96 Python CPU s versus 77.10 for PW. A single pair of
Python runs cannot price kernel evaluation.

## Source budget replacing PB

ReaderSlices counts cuts independently by cell and stage for
offers and projections, batch and stage for contractions, cell
and class for schedules and q for guards. Distinct projections
retain the shift and each split. Contract addresses omit shift
and share across cells in a batch. Check inclusion of the stage
4 width 32 requests in the paired set. Count consecutive slices
of at most the stated number of items inside each group.
Per-group count digest
`d7a11760344e0d78c2418c1cdb2c8b8577db2cbcbb73f8dea48f4b88f0ebc8c1`.

|Item|Count|Groups|Limit|Checks|
|---|---:|---:|---:|---:|
|Guard|13566|19|32|437|
|Offer|89283|279|32|2853|
|Projection|648152|279|256|2705|
|Contract|77246|41|64|1222|
|Schedule|16439|170|32|614|

The sum is 7831 checks. Keep all 2415 reserve checks from PB
even after clipping. At 80 B each this gives 819680 B. Retain
320000 B each for shared lemmas and interfaces. Add 16000 B
for Fuse, 12000 RS, 16000 PW, 16000 RG, 18000 PO, 8000 PD
and 8000 for late masks. The total is 1553680 B. This assumes
the same per-check price and aggregate reserve for decoding
and metadata proof as PB. The advantage over PB disappears
at 579 further checks. Reprice with actual emitted bytes and
queue-validated slice limits. Do not also charge the individual
proof allowances. Exclude Scalar and Defs as in PB.

## Time sensitivity

In the PW central calculation after the missing-cell correction,
the guard, offer, contraction and weighted components are
3555.35, 3409.59, 5372.37 and 6270.80 CPU s. Holding the rest
fixed, reduce these respectively by 10%, 50%, 0% and 0% to get
30452.08 CPU s instead of 32512.41. Also reducing the last two
by 10% each gives 29287.76 CPU s. These are alternatives for
testing. They do not establish savings against any time gate.
