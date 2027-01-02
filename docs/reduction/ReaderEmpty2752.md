# Empty and constant contributions in the batched Product calculation

W21.62 refines PC at 0b121828e with the PQ declaration prices
at 029d8d5e5. Use the same 33 computed cells, exact guards,
quota, support, sparse state and original term metadata checks.
This change is internal to the packed arithmetic.

## Two elementary equalities

In CellCommon at 315d20a4c the following statements suffice.

~~~lean
theorem live_terms (c : ℕ) (E : EdgeBank) (N : PairBank)
    (O M sh : ℕ) (s : Mix.State) (ts : List RawTerm) :
    termsAcc c E N O M sh s ts =
      termsAcc c E N O M sh s (ts.filter fun t =>
        !(E.get (groupIdx sh t.2.1 s.k t.1)).isEmpty)

theorem flat_edges (c : ℕ) (N : PairBank) (O M : ℕ)
    (k x y m older shift : ℕ) (es : List CompactEdge)
    (h : ∀ e ∈ es, e.shifts = []) :
    let z := edgesAcc c N O M k x y m older shift es
    z.2 = z.1 * O
~~~

For live_terms induct on ts, rewriting canonNat_eq through
the four fields and the group index. Split on the actual
edge list. Nil contributes the pair (0,0) by edgesAcc, so
both weighted additions are zero. For cons the term survives
unchanged. The induction hypothesis handles the remaining terms.
For flat_edges induct on es. The shiftsAcc call on the head
returns (0,0) by h. The first component adds flatW times the
successor top. The second adds exactly this product times O.
Apply the induction hypothesis and right distributivity.
The same induction shows independence of shift. A group with
just one flat edge among shifted edges need not be constant.

Apply the filter only to arithmetic. In particular keep the
shift bound on each original term in checkStepAt. A term of
shift 5 and empty edge list still fails its first test even
though its numerical contribution is zero. Leave the original
pay and loss computation unchanged. Derive empty and flat flags
from the actual EdgeBank lookup at each bounded index, checking
their agreement when materializing a small flag table. Do not
infer emptiness just from a missing packed address.

## Short accumulation

For the 18 nonempty groups at k = 0 all shifts are empty.
Check this property on the actual bank. For each split x take
its top contract value Vₓ from the existing dense PC computation.
Store Vₓ with stride 284 bits, omitting the flat copy. For a
bundle of up to eight splits accumulate

    extra = ∑ t, weight(t) · ∑ x, Vₓ(t) · 2^(284x)

over just the constant groups. Keep the full PC term key,
including older, even though shift no longer affects this sum.
Here x is relative to the start of the bundle. Each Vₓ < 2^133
by PC. The original row bound pay + 2^135 · ∑ weight < 2^284
implies every product sum fits its field, even before imposing
the stronger 142-bit final check. For split x extract z at
284x and add it to the ordinary unrounded scalar. Check the
combined scalar plus 2^68 is strictly below 2^142.
Then add z times the 48-field unit vector to the ordinary
panel. By flat_edges this is its exact contribution, and by
dominance each combined field is at most the combined scalar.
There is no carry. Round only after both additions. In the
logical 144-bit bank the same argument gives the original fields.

At k = 0 all contributions are constant, including pay.
The 49 guard fees at fixed k = 0 and t agree by the first
branch of computeGuardFee. The normal packed output can
therefore be recovered by repetition at every such state.
No further guard savings are priced here.

## Exact replay and census

Use the combined.py and rows inputs of ReaderCombined2752.
From the repo root run

~~~sh
python3 -I -B docs/reduction/scripts/ReaderEmpty2752.py < "$scratch/combined.py" > "$scratch/empty.py"
python3 -I -B "$scratch/empty.py" "$rows"
python3 -I -B docs/reduction/scripts/ReaderEmptyCuts2752.py
~~~

The transformed replay digest is
92f4645438836b729d6b8bd44336293807a4832ebbfc00d4021c9932afdb9a37.
The output digest is
11e94c970346ab9c3269f5493627b9415b0c23efb908325b067e6e39c0f580af.
All 33 rows and targets match. The full 84-row totals are
28079.496725589, 9623.986783155 and 7034.283003746 μG.
Of 1324128 merged terms, 197577 use empty lists and 257980 use
nonempty constant groups. Their split counts are 613033 and
715694 respectively. The pilot still executes 822160 edge visits
and the same 5946689 shift contributions. This is distinct from
the PC optimization skipping zero polynomials on individual edges.

ReaderEmptyCuts2752 retains the old stream boundaries and prices
constant cases as full projections. Nonempty projections number
533522 and contracts 63537, giving 2166 and 1016 slices. Guard,
offer and schedule counts are unchanged. There are 7086 slices
and 2003 quartet declarations. Relative to PQ this removes
250 · 112 = 28000 B. Reserve 18000 B for the flag table, new
lemmas, checks and short accumulator. Net −10000 B at zero μG.
Without PQ the gross difference is 745 · 80 = 59600 B.
Use the smaller credit only once.

For the 6270.80 CPU s weighted component of PC, suppose half
scales with merged terms and short arithmetic removes 80 percent
of that part for the 257980 constant terms. This gives 488.70 s.
Reserve 88.70 s for flags, projection and assembly, yielding a
400 CPU s sensitivity. Count zero time saving from empty lists
since existing reductions of zero could already be cheap. At
zero displacement the change costs 88.70 s. Test the complete
q = 12 through 18 paired block for time, replay and peak memory.
No Lean timing or source saving is established.
