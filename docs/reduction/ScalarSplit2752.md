# Scalar C and E memory split for W11

Source at 1c37db3f2. Module suffixes below use the prefix
Uniform2752FinalPProduct. Preserve the namespace
Uniform2754.ChainDetailed.Product, settings, all public declarations
and axiom commands. The release gate for **each** piece including
the final importer is fresh success below 8,000,000,000 bytes
peak RSS. The split is a proposal until those measurements exist.

## Failure diagnosis

See [ScalarScreen2752](ScalarScreen2752.md) for both failing logs.
The only location reported is interpreter. There is no last
declaration or stack trace. No evidence identifies a particular
block, table or cumulative process state as the cause.

ScalarCellsC and ScalarCellsE each define eight valT functions
as nested comparisons and natural literals. Neither file executes
eval%. FullLowDefs and the Cell modules already built their banks
in other modules. Each scalar file contains **112** decide +kernel
calls, fourteen per cell. There is one terminal seed check, eleven
separate checkBlockStep checks, one initial root comparison and
one combined checkCellRadii. The subsequent proofs use previously
proved parts. Do not replace them with another closed decision.

In ScalarV2 lines 249–306 each block decision checks k from 0
through q. Put N = q−k. checkRowStep builds an (N+1) by (q+1)
matrix of yInt including fullLow lookups and an (N+1) square
matrix of selWeightInt. Each of q+1 output positions takes a
maximum over w of N+1-term dot products. The scalar inequality
uses the weighted sum of these maxima. The separate radius check
covers every b < 11, k ≤ min 8 q and m ≤ q−k. Each rounded
call uses a dot product of length k+m+1.

| Scope | Step rows | Dot terms in steps | Selector candidate pairs | Radius checks | Radius dot terms |
|---|---:|---:|---:|---:|---:|
| C | 1584 | 5390550 | 15254283 | 11088 | 138138 |
| E | 1672 | 6402308 | 18657023 | 11880 | 153186 |
| C last cell 26_16 | 297 | 2058210 | 6571719 | 2277 | 36102 |
| E last cell 27_16 | 308 | 2375912 | 7822199 | 2376 | 38874 |

For each b,k count (q+1)(N+1)² dot terms and
(N+1) times the sum over w from 0 through N of (w+1)(N−w+1)
candidate pairs. These are mathematical loop counts for a shared
matrix with all entries evaluated once. They neither measure
reduction sharing nor predict resident bytes.

## File boundaries

1. Keep the existing parent names as importers. Extract whole cells
   along the following lines, first testing the largest q in each.
   C has 8_16, 11_16, 13_32, 16_16, 18_32, 21_16, 23_32, 26_16.
   E has 9_32, 12_16, 14_32, 17_16, 19_32, 22_16, 24_32, 27_16.
   In C the last valT starts at 5100, seed at 6098, block zero
   at 6103, radius at 6157 and cellScalar at 6162. In E these
   boundaries are 5365, 6399, 6404, 6458 and 6463.
2. For a coarse first trial give each cell its own module importing
   FullLowDefs and its one CellQ_UDefs. Keep everything through
   cellScalar_ok there. Import FullLowV2 in the parent for
   fullLow_template_le and the unchanged fullRadius and scalarRootBound
   proofs. Keep the original noncomputable sections balanced.
   A short cell also needs its original probes, including q=8
   which has no scalarRootBound.
3. For high q or an oversized trial isolate valT and seed in a
   module importing FullLowDefs only. Give each block its own
   module importing this one. No CellQ_UDefs, EBank or GBank
   import is needed directly for a step. A separate radius module
   imports valT and CellQ_UDefs and holds root_ok and rad_ok.
   The join imports the eleven block proofs and the radius module.
   Keep blk_all_ok and cellScalar_of_parts verbatim. No valT copy,
   new numerical hypothesis or re-evaluation at the join.
4. If the radius module exceeds the gate, isolate b as below.
   If one block exceeds it, split k. Try [0,2), [2,5), [5,10),
   [10,q+1) for q ≥ 10, then singleton k for any failing range.
   Keep other ranges untouched. Use separate queue modules,
   since section boundaries do not reset a process.

## Join statements

Use ScalarV2 and FullLowBuild. In the following signature take
fl : Uniform2754.Small.Packed.Low, q u b : ℕ, cur next : ℕ → ℕ,
T : ℕ → ℕ → ℕ and R : ℕ → ℕ → ℕ → ℕ.

~~~lean
theorem block_of_rows
    (h : ∀ k < q+1, checkRowStep fl u b q cur next k = true) :
    checkBlockStep fl q u b cur next = true

def radiusBlock (fl : Uniform2754.Small.Packed.Low) (q u : ℕ)
    (T : ℕ → ℕ → ℕ) (R : ℕ → ℕ → ℕ → ℕ) (b : ℕ) : Bool :=
  (List.range (min 8 q + 1)).all fun k =>
    (List.range (q-k+1)).all fun m =>
      natLeBool
        (Uniform2754.Small.Packed.rounded
          (fl (Uniform2754.Small.Packed.shape u b) k m)
          (T (b+1)) (k+m) (fullDenom u b k m))
        (R b k m)

theorem radii_of_blocks (h : ∀ j < 11, radiusBlock fl q u T R j = true) :
    checkCellRadii fl q u T R = true
~~~

Unfold the outer check and use List.all_eq_true.mpr followed by
List.mem_range.mp on the index membership. For a range [l,h)
certify (List.range (h-l)).all (fun j => F (l+j)) = true.
To recover F k split on the listed endpoints and specialize
List.all_eq_true.mp at j=k-l. The selected bounds give j<h-l
and l+j=k. Use the condition k<q+1, including the last row.
For the eleven radius certificates use interval_cases exactly as
in blk_all_ok. Preserve the different parameter orders of
checkBlockStep and checkRowStep.

## Arithmetic fallback for one large row

~~~lean
def selDiag (p d N w m : ℕ) : ℕ :=
  Uniform2754.Small.Packed.totalN (fun i =>
    if i ≤ m ∧ m-i ≤ N-w then selPairInt p d N w i (m-i)
    else 0) (w+1)

theorem selDiag_eq (p d N w m : ℕ) :
    selDiag p d N w m = selWeightInt p d N w m
~~~

Apply totalNeq to the inner j sum. If i ≤ m and m−i ≤ N−w
there is exactly one matching j in range (N−w+1), namely m−i.
Use Finset.sum_eq_single and equality of the Boolean and natural
tests. Otherwise every summand is zero because i+j=m with
j ≤ N−w implies both guards. This proves the equality termwise
in i, without an assumption on w. Omitting i ≤ m would create
a false match at i=1,m=0,j=0 under natural subtraction.

Define a second checkRowStep using selDiag only in cMat.
Prove equality by function extensionality on the five selector
arguments and substitution before deciding any concrete row.
For q=27,k=0 there are 113680 candidate pairs versus 11368
diagonal tests, since the latter count is (N+1)²(N+2)/2.
Dot products and radius checks are unchanged. Measure before
combining this change with the split.

## Acceptance and escalation

For each pilot record module, source blob, imports, target process
RSS, CPU, success, trace, nonempty olean and all axiom reports.
Check the log for memory exceptions even with a success marker.
Measure the join and the ScalarAllV2 consumer separately. If the
thin valT module alone crosses the gate, first measure an import
control through the queue with the same dependencies. Splitting
the arithmetic cannot fix a dependency floor. No 8 GB claim
follows from the old 16.78 GB failures or from these loop counts.
