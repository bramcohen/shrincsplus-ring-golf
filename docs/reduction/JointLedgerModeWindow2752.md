# Mode window for the canonical joint ledger

The canonical ledger has a physical operation for each flag and mode. The
`Ledger.base` map changes only the stored flag number, and `Dated.fill` changes
only its first-date mix. The plain, free, and forced matrices constructed by
`jointLedgers` are therefore still the matrices stored in the filled data.
The mode calculation below identifies the matrix in each emitted local with
the one used by `canonicalNeeds`. This is an exact source argument. It has not
yet been kernel checked on the installed build.

Write `j = c.2.2`, `day = 4*b+l`, and `d = day-j`. The local emitter ranges
over `0 ≤ l < 4` and requires `j < day ≤ j + (if c.1 then 2 else 6)`.
Consequently `1 ≤ d ≤ 6`, including both endpoints. Natural subtraction is
exact in this range, so `j+d = day`. Euclidean division gives
`(j+d)/4 = b` and `(j+d)%4 = l`. The free mode `d` thus decodes to
`(force,free) = (0,2^l)` in `modeForceFree`. This is exactly the matrix
placed in the first local pair by `jointLedgers`.

The optional second pair has mode `d+6`, with `7 ≤ d+6 ≤ 12`.
Here `j+(d+6)-6 = day`, so its decode is `(l+1,0)`. The pair is
emitted only when `x.forced l = some op`; the canonical constructor
returns that `some` precisely when the corresponding arrival site is
nonzero, and its `op` is `buildMatIn` with force `l+1` and free zero.
The plain mode zero decodes to `(0,0)` without a date premise.

The remaining `RawPaid` argument needs a fee comparison for each matrix
inside `n < Gather.size M` and `h ≤ M.l`. Outside this window the
`rawFee` guard yields zero. The `aCore` guard also yields zero, and the
tail filters have no entering index matching `n`, so their sums vanish.
The finite in-window fee comparisons remain open. This mode argument
does not claim `LedgerTests jointLedgers` or a closed security certificate.

## Per-occurrence tail normalization for the remaining comparison

Fix an active tail summand with entering count `c_in`, arrival count `m`,
exit count `c_out`, and the canonical `M` and `T`. Put `Q,L` equal to
`tailMaskCounts M b T.support T.force c_in m c_out`, `P` equal to
`M.sites.foldl max 0 - Dated.mk.u * min c_in T.k`, and `C` equal to the
slot-fee product `matrixCap M`. The actual summand in `rawTailStep` is
`Q*C*P^m/tailStepDen` on the quiet side and the analogous `L` term on
the loud side. Its external scale is

`Boundary.scale (b+1) c_out / Boundary.scale b c_in`
`= 16^(c_out-T.l) / 16^(c_in-T.k)`.

The already written `tailStepDen_scaled` identifies
`tailStepDen * 16^(c_in-T.k)` with
`D * (2^88)^4`, where
`D = radix b^(c_in+m+forced+1) * tailDiv coreK T c_in m forced`.
The book transport makes `radix (bookOf b) = radix b`.
Since `foldDen = coreK.mass * (2^88)^4`, rational cancellation shows
that the scaled two-color summand is exactly `Dated.tailCharge foldDen
D coreK.mass (16^(c_out-T.l)) (Q*C*P^m) (L*C*P^m)`.
These are exact algebraic identities. The equality of the two count
presentations and their aggregation are still Lean gaps.

There is a shorter route to the per-occurrence `Fits` proof that avoids
reindexing `Exact.sideSum`. Put `x=Q*C*P^m`, `y=L*C*P^m`, and let `v`
be the exact tail coefficient. `tailMaskCounts_sum_le` gives
`Q+L ≤ radix b^(c_in+m+forced+1)*v`, hence
`x+y ≤ radix b^(c_in+m+forced+1)*v*C*P^m` by distributivity and
monotonicity. `buildTailIn_tailDiv_dvd` supplies `tailDiv ∣ coreK.mass`.
Apply the already checked `Exact.payCombined` directly with these
values. Its conclusion is

`(x+y)*coreK.mass*H ≤ C*(coreK.mass/tailDiv*v*H*P^m)*D`,

where `H=16^(c_out-T.l)`. The middle product is precisely
`C*tailWeight coreK T (buildMaskIn b T.support T.force)
c_in m c_out*P^m`. `Dated.tailNormalize` divides the inequality
by the positive `D*foldDen`, and `Dated.tailPiece` places the resulting
pair at the emitted row's compressed entering and exit indices and
tag. This yields the local tail fee bound without proving an exact
`sideSum` identity. The remaining Lean gaps are the per-occurrence
normalization and guard alignment, the core-row fee decomposition,
and the sum through `Dated.crossOccurrences`. This is not yet a
completed `RawPaid` proof.
