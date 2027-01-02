# RL-25. Splitting three kernel-checked certificates

Source pin `9b2adca0252d6d92a896e7e4ec271dd257c451f2`. The pilot covers the
two ChainRim modules at slots 0–1 and 10–11 and Interior Sieve data 5.
The public data, theorem names, theorem types, and consuming module paths
are the same. Each new computational check uses kernel reduction.

## ChainRim

Keep the histogram triple and its projections in one provider per slot.
All interval helpers refer to that provider's `f`. Write
`Valid f a b` for the assertion that every rank in `[a,b)` passes.

If `Valid f a (a+n)` holds, then `slice f a n = true`. For zero,
the checker returns true. For the successor case, restrict the hypothesis
to `[a,a+n)` for the induction hypothesis. Apply the original hypothesis
at `a+n` for the last conjunct. The existing `sliceValid` proves the
converse. Use both directions to recover each public slice of length 80
from the four checked intervals of length 20, joined with `Valid.next`.

There are 72 checks of length 20 per slot covering `[0,1440)` and one
check of length 5 for `[1440,1445)`. Group three original 80-rank slices
in each of six helpers. The final five ranks have a separate helper.
The original modules re-export their named slices and use the existing
`fastRankEq` and `Valid.done` assembly. Check the original spectrum
equality in a separate module for each slot. Its type must use the same
`bins`, `xyz`, and radix as the old proof.

## Interior Sieve

A cell check at `(eta, M, col)` binds the projected column once, then
checks descending indices, the 288-bit element bound and the encoded
row equality. Unfolding the binding gives exactly the body of the inner
`List.all` in `goodE`. Keep `goodE` and the original `rows` unchanged.

At a fixed eta, index rectangles by `b < 12` and `c < 3`. Check
`M = 3*b+m` for `m < 3` with `M < 34`, and `col = 7*c+k` for
`k < 7`. A rectangle therefore checks at most 21 cells. Put three
consecutive M blocks at a fixed eta in each helper, for nine closed
decisions per helper. Out-of-range M values in block 11 can return true
without projecting a row.

For any `M < 34` and `col < 21`, take `b = M / 3` and
`c = col / 7`, with offsets `M % 3` and `col % 7`. The division
identities reconstruct the original coordinates and the remainders lie
in the checked ranges. The hypothesis `M < 34` discharges the last-block
guard. Specialize the two `List.all` proofs to obtain the three original
cell checks. To recover each `goodE 5 rows eta part`, a mismatched
`M / 12` returns true at the outer guard. For a matching part, apply
the complete cell check to each of the 21 columns. The nine original
`goodE` constants then prove `rows_good` by their existing cases.

## Build acceptance

The split bounds closed decisions and groups of work. Provider evaluation,
spectrum checks, imports, and accumulated allocations still require VM
measurements. Submit the providers, split helpers, original module roots,
and their normal consumers. Record peak RSS and wall time per unit against
8 GiB and 1,800 s, and compare packed size and serial replay for the same
workload. The proof split itself gives no serial-time estimate. No build
claim is made in this note.
