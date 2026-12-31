# Replace the final eighteen front aggregate trees by checked lists

Extend K2 of LowBillKernel2752. This only replaces AW in
Uniform2752RetainedFrontAgg0 through Agg3 and its interface in
Uniform2752RetainedFrontExtra and ExtraR30. Keep every upstream
ChunkW tree, group and menu check. The aggregate only occurs
through its leaf list after rhs_eq.

## Checked interface

    def hist (xs : List (Nat × Nat)) : Nat :=
      xs.foldl (fun a p => a + (p.2 <<< (40*p.1))) 0

    def fits (xs : List (Nat × Nat)) : Bool :=
      xs.all (fun p => decide (p.1 < 2991)) &&
        decide ((xs.map Prod.snd).sum < 2^40)

    theorem weighted (xs ys : List (Nat × Nat))
        (hx : fits xs = true) (hy : fits ys = true)
        (he : hist xs = hist ys) (f : Nat → Nat) :
        (xs.map fun p => p.2 * f p.1).sum =
        (ys.map fun p => p.2 * f p.1).sum

For R=2^40 fix k<2991 and take D k to be the sum of second
components on the sublist with first component k. Distribute each
input term at its unique k in the range. Commuting finite sums
gives hist = ∑ D k R^k by the shift identity and fold induction
generalized to arbitrary initial accumulator. Each D k is bounded
by the full sum. Lower digits through k−1 sum to less than R^k
by induction, and terms after k are multiples of R^(k+1).
Thus hist / R^k % R equals D k. Equality and the same finite
sum exchange with f k in place of R^k give weighted.

Replace aggOK by the original group-range predicate, fits on
xsOf c and the new decoded list, and equality of hist. Apply
weighted for f = MK q r i h where rhs_eq previously used acc_sum.
Keep sum_flatMap_wl and Mg_MK, including their group-range premise.
Use the decoded list wherever EXw, EXw_eq, EX_field and extra_sum_le
previously took A.wl. Those proofs after the histogram step need
only a list. In particular the exChk tests at widths zero and 320
remain intact. There is no claim of tree equality.

Read each page of up to 128 records by successive shifts of 52.
The low 12 bits are the key, the next 40 the weight. Pass the
intended record count explicitly for the last page. The equality
check itself certifies the decoded data even if a page is malformed.
Use only ordinary Nat literals, structural folds and kernel decisions.

## Replay

Run python3 -I -B docs/reduction/scripts/FrontHistogram2752.py.
Output SHA256 5ba93b0b532f5dfbed80b51d58b93c21c96f1f8f5f132c3053f0911b9cde9f89.
The parser checks the kofC threshold tree, expands subtree references
and reconstructs xsOf and AW.wl. All 18 nonempty columns match.
The 40945 terms map to 8034 stored entries. The largest total
weight needs 34 bits. Column one alone has 10902 and 1558 entries.
The existing aggregate expressions occupy 200240 bytes excluding
headers, and the hex pages with delimiters 104360. Reserve 32000 B
for proof, page reader, instance changes and interfaces. Apply
only where the aggregate trees would otherwise ship.

The four historical module user times total 105.66 s. At the K2
20% sensitivity less 5 s for reading pages the saving is 16.132 s.
Large shift traffic might erase this benefit. Test column one first
and retain the original path if slower. No separate K2 credit.
No savings in a parent already omitting these trees or checks.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 10.7.4 and 11.6.3 W17.FH | 3 | astra-w17 | FrontHistogram2752 instead of K2, stage 4 arithmetic | 0 | −63880 | −16.132 |
