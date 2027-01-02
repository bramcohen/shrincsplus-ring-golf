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

### Active tail summand and compressed indices

The following is a worked equality for one summand, conditional on the
guards in `rawTailStep` and on positive denominators. Let
`M = opMatIn k c prev R b f mode` and
`T = opTailIn k c prev R b f mode`, fix entering count `a`, arrival count
`m`, and exit count `z`, and put

`ql = tailMaskCounts M b T.support T.force a m z`,
`P = M.sites.foldl max 0 - Dated.mk.u * min a T.k`,
`C = matrixCap M`, `H = 16^(z-T.l)`, and
`D = radix b^(a+m+(if T.force ≠ 0 then 1 else 0)+1) *
tailDiv coreK T a m (if T.force ≠ 0 then 1 else 0)`.

For either component `v` of `ql`, the summand after boundary scaling is

`(v*C*P^m : ℚ) / tailStepDen b T a m *
  (Boundary.scale (b+1) z / Boundary.scale b a)`.

The definitions `Boundary.scale b a = 16^(a-T.k)` and
`Boundary.scale (b+1) z = H` hold because `buildTailIn` sets
`T.k = Boundary.centers b` and `T.l = Boundary.centers (b+1)`.
`bookOf_radix_eq` replaces the book radix by `radix b` in
`tailStepDen_scaled`, giving
`tailStepDen b T a m * 16^(a-T.k) = D*(2^88)^4`.
As `foldDen = coreK.mass*(2^88)^4` and `coreK.mass > 0`, rational
cancellation identifies the scaled summand exactly with the corresponding
component of
`tailCharge foldDen D coreK.mass H (ql.1*C*P^m) (ql.2*C*P^m)`.
No numerical inequality is used in this equality.

The row coordinates also match definitionally:
`Boundary.index b a = min a T.k` and
`Boundary.index (b+1) z = min z T.l`. The `atKey` conclusion of
`tailCountsFits` therefore has the compressed entering and exit indices
used by `tailQuiet` and `tailLoud`, provided its occurrence tag and the
`rawTailStep` guards have been matched to the emitted tail row. That
guard-to-row correspondence and the finite aggregation are still gaps.

The remaining guard match has a finite case split. Put
`B = buildMaskIn b T.support T.force`. The initial polynomial
`startPoly B` has length `1 + forced B`: it is `[1]` when the force is zero
and one `step` of `[1]` otherwise. For any nonempty polynomial `v`, the
definition of `step v x y` has length `v.length + 1` and remains nonempty.
Both `repeated` loops therefore give
`(tailPoly B a m).length = a + m + forced B + 1`.
Thus a row enumerated by `emitCell` has `z < tailPoly.length`, hence
`z ≤ a + m + forced B`; this supplies the explicit exit-count guard of
`rawTailStep`. Its remaining guards are the same entry range, arrival
range, core-or-large-arrival condition, `z ≤ T.after`, `d_exit ≤ T.hi`,
and tag test as in `emitted`, after substituting
`B = buildMaskIn b T.support T.force` and the installed `coreK`.
If the polynomial coefficient at `z` is zero, `tailMaskCounts_sum_le`
forces both quiet and loud counts to zero, using the already proved
`modeForceFree_fst_le` bound `T.force ≤ 4`; the omitted `emitted` row then
has no physical tail charge. The Lean proof of this guard equivalence,
including the zero-coefficient and out-of-range cases, remains open.

For the polynomial-length sublemma, the approach is to prove that `step`
adds exactly one entry to a nonempty list, then induct twice over `repeated`.
The initial `[1]` or `step [1]` determines the force offset. Estimated Lean
work is fewer than 60 proof lines in the existing `TailStep` and `TailLaw`
modules. Measured before this edit with `tools/build.py --source-size`:
`TailStep` has 4/1,000 entries and 25,002 bytes; `TailLaw` has 751/1,000
entries and 2,713,434 bytes. These are source closures, not kernel passes.

### Core-row payment comparison

For a core row `r = (a,z,t,row)` of the canonical `M`, `buildMatIn` takes
its core from `Core.core` with input `k = M.k`. The latter enumerates its
entering coordinate from `List.range M.k`, and emits only tags zero and
one. Thus the needed row facts are `a < M.k` and `t ≤ 1`; their Lean
extraction from the nested `foldlM` is still a gap. In particular,
`Boundary.index b a = min a M.k = a` and the entering boundary scale is
`16^(a-M.k) = 1`.

Fix a matching raw core term with exit `z` and tag `t`. Its quiet or loud
numerator is the corresponding component of
`split Dated.mk M a z row`, times `Dated.mk.scale`. The denominator is
`foldDen`. Boundary scaling multiplies by `16^(z-M.l)` because the
entering scale is one and `M.l = Boundary.centers (b+1)`. This is exactly
the component of `coreFee foldDen ... M a z t row`, whose `coreScale M z`
is `16^(z-M.l) * Dated.mk.scale`. The fee gate selects compressed indices
`n=a`, `h=min z M.l` and Boolean tag `m` with `m.toNat=t`.

The remaining physical-envelope argument must partition the filter in
`rawCoreStep` by `(a,z,t)` and sum these component equalities over the
bounded exits. This is separate from the `RawPaid` core fee comparison:
`upperPair` already stores `aCore` from the same `coreParts` entries.
The latter uses the occurrence-cover route below. Neither physical
sum exchange nor `RawPaid` is yet a Lean theorem on this branch.

### Core fold invariant and filter partition

The next approach is a structural invariant of `Core.core`, independent of
the numerical success proof. The existing theorem
`Exact.coreSuccess` already expresses a successful output as a flattened
`List.range C.k` of `exitRange` and `coreOut`; its failure case yields the
empty default list. For a list of core rows `out`, let `Good out`
mean that each `(a,z,t,row)` in `out` satisfies `a < C.k`, `z ≤ C.after`,
and `t ≤ 1`.
The outer `foldlM` starts at `[]`, which is good. Its current `a` belongs to
`List.range C.k`. The inner `foldlM` starts with the previously good output.
At each exit `z`, its membership in
`List.range (min (a + forced + active) (C.after + 1))` gives
`z ≤ C.after`. Failure returns `none`; success appends zero, one, or two
rows, and the only possible appended rows are `(a,z,0,fields K ...)` and
`(a,z,1,fields K ...)`. Both are good because `a < C.k` and
`z ≤ C.after`. Thus success of
the inner fold preserves `Good`, and success of the outer fold does too.
The `Option.getD []` in `buildMatIn` preserves the result: a failed core
has no rows, while a successful core has only good rows. Since
`(buildMatIn ...).k = bookK b = (buildCoreIn ...).k`, every canonical core
row has `a < M.k`, `z ≤ bookAfter b`, and `t ≤ 1`. This argument uses no site cap; the site
cap proves success separately.

For the fee sum, fix `n,h,m` and abbreviate `parts r = coreParts mk M r`.
The list `coreEntries M n` is the second projection of the `parts` lists,
filtered to entering coordinate `n`. The definition of `coreParts` either
returns `[]` or one pair whose first coordinate is precisely the row's
`a`. Hence filtering the flattened list on `p.1 == n` is equivalent to
filtering the core rows on `a == n`, then flattening their `parts` and
discarding that coordinate. The `localFee` fold is additive under list
append by the existing `Dated.localAppend` argument, so it is the sum over the matching core rows
of `localFee den n h m (parts r)`. Applying `coreFee` to each row is valid
by the invariant above. Its gate discards all rows except those with
`h = min z M.l` and `m.toNat = t`. The remaining quiet and loud terms are
the terms of `rawCoreStep` after boundary scaling, as calculated above;
one must sum them over all exits `z` with `min z M.l = h`. The invariant
places every contributing core row in `Finset.range (bookAfter b + 1)`.
The exact finite sum exchange and its Lean range proof are gaps. Together they would
give the desired core equality at every in-window cell.

Estimated Lean work for this bridge is one row-bounds corollary of
`Exact.coreSuccess` in the small existing `CoreEmit` module, and two
list-filter/additivity lemmas in the joint
fee module; no finite table is needed. The proof has not been transcribed
or kernel checked. The exact Lean statements and the tail aggregation
remain gaps, and this section does not establish `RawPaid`.

## Tail-payment package split

Approach: move the existing constant `mk` from `Uniform2752InteriorJointDated`,
and `localFee` and `matrixCap` from `Uniform2752InteriorJointCrossSum`, into a
small imported module based on `Uniform2752InteriorJointGather`. Make `Dated`
and `CrossSum` import that module, and make `EntryFees` import it directly. The
definitions and their names remain unchanged. `PiecePay` and `TailFits` then
avoid the unrelated `Cross -> Ends` import chain. `TailCountsFit` uses no
declaration from `RawWindow`, so drop that import. This changes imports and
the location of three definitions, not the tail-payment argument or theorem
statement.

Measured before the split with `python3 tools/build.py --source-size` on
`0bdfd9a17f992439770e18aa2a8ab7eaa9a2fb14`: `TailCountsFit` has 5,362
source entries and 15,983,205 bytes; `RawWindow` has 5,353 entries;
`TailFits` has 4,693; `PiecePay` has 4,669; `EntryFees` has 4,666;
`CrossSum` has 4,665. `Gather` has 9 entries and 44,695 bytes. The
4,600-entry path passes through `CrossSum -> Cross -> Ends`.

Estimate before editing: `TailFits` and `TailCountsFit` should each fall below
the 1,000-entry source gate after this split; the actual figures must be
measured again. The worked argument is definitional: all three moved definitions
retain their exact bodies and namespace, while the proofs in `EntryFees`,
`PiecePay`, `TailFits`, and `TailCountsFit` retain their existing statements.
There is no new mathematical lemma or certificate claim in this packaging step.

Measured after the split with the same command in the working tree:
`TailCountsFit` has 768 entries, 2,769,552 bytes, and 763 local modules;
`TailFits` has 767 entries and 2,767,057 bytes; `PiecePay` has 14 entries;
`EntryFees` has 11 entries; the new `FeeCore` has 10 entries. These are
source-plan measurements, not a Lean kernel result. `CrossSum` remains a
larger 4,666-entry root because it still needs `Cross` and `Ends`.

### Lightweight fee append law

Approach: place the existing `feeAppend` and `localAppend` proofs in
`Uniform2752InteriorJointFeeCore`, which already defines `localFee` and
is imported by `CrossSum`. Remove their old copies from `CrossSum`; keep
the statement and namespace of `localAppend` unchanged. The small fee
module then exposes list additivity without importing `Cross -> Ends`.

Measured before this move with `python3 tools/build.py --source-size` on
`cc67855f027aaa158f4af862b2b3b4b91ed2c766`: `FeeCore` has 10/1,000
entries and 45,362/33,554,432 bytes, `EntryFees` has 11 entries and
48,175 bytes, while `CrossSum` has 4,666 entries and 13,703,278 bytes.
Estimated after the move: the `FeeCore` closure remains 10 entries, with
only the two proof bodies added to its own file. This is a source estimate,
not a kernel timing estimate.

The worked argument is the existing induction on the left list of entries:
`fees den h m (xs ++ ys)` splits into the `plus` of the two fee folds;
the induction step uses `Gather.plusAssoc`. The `localFee` equation then
follows by distributing `filter` and `map` over append. No mathematical
statement or proof obligation changes. A direct core-row filter
partition would still require a list identity and finite sum exchange;
the occurrence-cover route below supplies the list identity already.

Measured after the move with the same source-size command in the working
tree: `FeeCore` still has 10/1,000 entries and now has 46,006/33,554,432
bytes. This is a static source measurement; the shared VM kernel check is
pending.

### Reuse the occurrence cover for the core payment

The first core-row plan above can avoid an extra filter/flat-map theorem.
Approach: use the already existing `Dated.crossOccurrences` with the core
occurrence list `xs = M.core` and map `C = id`. Its `cx` equation is
`List.map_id`; the tail occurrence list and `ty` equation are supplied by
`Exact.occurrencesRows`. The theorem itself calls `sumFits` and
`localAppend`, so it already partitions the whole fee fold into local
core and tail pieces.

For a core row `r = (a,z,t,row)`, take its price pair to be
`atKey n h m a (min z M.l) t (corePair foldDen M a z row)`.
The new row-bounds corollary supplies `t ≤ 1`. The existing `coreFee`
equation then makes this pair fit its single `coreParts` fee: when the
gate is false the price and fee are both zero, and when it is true the
quiet and loud entries agree exactly and their sum fills the total
allowance. No `splitMono` assumption is needed because the physical and
fee rows are the same canonical row.

Inside the window, unfolding `aCore`, `coreEntries`, and `localFee`
identifies the core allowance with the `localFee` of the flattened
`coreParts` list by definition. `coreFee` gives equality of the first
two coordinates of each local fee with its gated `corePair`; the third
coordinate is zero. `localAppend` and the coordinatewise definitions
of `plus` and `sumPairs` then give the exact core cover identity:
the two coordinates of `aCore M n h m` equal those of
`sumPairs P M.core`. The per-row `coreExactPiece` supplies the `Fits`
part. This core identity still needs a Lean proof.

This `RawPaid` core comparison does not involve `rawCoreStep`: the
canonical `upperPair` stores `aCore` directly. The finite exit sum
exchange with the boundary-scaled `rawCoreStep` belongs to the separate
physical-envelope argument for `jointWeight`. It remains a gap there,
but is not a premise of the core `RawPaid` payment. The tail occurrence
comparison and final `RawPaid` instantiation remain gaps here.

Estimated work for this route is a small per-row `Fits` lemma and one
core coordinate-sum lemma, followed by the already required tail cover.
The estimate is in proof obligations, not a build-time or source-size
measurement. The exact list identities in `crossOccurrences` are existing
Lean theorems; this argument does not change their statements.

The per-row `coreExactPiece` has now been written in `PiecePay`. It
rewrites by `coreFee`, applies the existing gate lemma, then uses
reflexive inequalities for the two split components and their sum.
Measured with `python3 tools/build.py --source-size` in the working tree:
`PiecePay` has 14/1,000 entries and 56,899/33,554,432 bytes. This is a
static source measurement. The Lean proof and axiom report still need a
shared VM check, and the core coordinate-sum identity remains open.

The next coordinate step, `coreExactCoordinates`, has been written in
`PiecePay`: after `coreFee`, the `atKey` and `gate` predicates are the same
Boolean condition, so the first two coordinates agree in either branch.
Measured with the same source-size command after writing it, `PiecePay`
still has 14/1,000 entries and now has 57,410/33,554,432 bytes. This
theorem awaits a later kernel check; summing the coordinates over
all core rows remains a Lean gap.

### Sum the core coordinates without the cross-sum import

Approach: move the existing definitions `addPair` and `sumPairs`, with
unchanged bodies and names, from `CrossSum` to `FeeCore`. `CrossSum`
already imports `FeeCore`. This lets `PiecePay` state the exact core
coordinate-sum identity while keeping its small import closure.

Measured before this move with `python3 tools/build.py --source-size` on
`d54196bc5ef4a5f0f6aa5c1d8158179b2c79910f`: `FeeCore` has
10/1,000 source entries and 46,006/33,554,432 bytes; `PiecePay` has
14 entries and 57,410 bytes. The earlier `CrossSum` measurement at
`cc67855f027aaa158f4af862b2b3b4b91ed2c766` was 4,666 entries.
Estimated after the move, the two small closure entry counts remain
unchanged. The added proof is a list induction, not a new numerical
computation; VM time remains unmeasured.

For an arbitrary list `xs` of core rows, define `P r` as the gated
`corePair` above and assume each row tag is at most one. At `[]`, both
`sumPairs P []` and `localFee` of the empty flattened list have zero
quiet and loud coordinates. At `r :: rs`, `sumPairs` is `addPair` of
`P r` and the rest, while `localFee` of the flattened parts is `plus`
of the row fee and the rest by `localAppend`. `coreExactCoordinates`
identifies the first two coordinates of `P r` with the row fee, and the
induction hypothesis identifies the remaining coordinates. The
definitions of `addPair` and `plus` make the sum coordinatewise, so both
equalities follow. Instantiating `xs = M.core` and using
`core_row_bounds` gives the canonical core sum. The tail cover and the
final `RawPaid` application remain gaps.

Measured after writing the small-module move and `coreSumCoordinates`
with the same source-size command in the working tree: `FeeCore` remains
10/1,000 entries and is 46,204/33,554,432 bytes; `PiecePay` remains
14/1,000 entries and is 59,587 bytes. The new sum theorem is a source
proof awaiting a shared VM kernel check. The canonical instantiation and
tail cover remain gaps.

### Exact tail-loop index bridge

Approach: identify the ranges of `upperPair` with the occurrence list
before exchanging its sums. This is a definitional arithmetic step, not
a numerical table check. For `T = buildTailIn k c prev R b f force`, its
`before` field is `bookBefore b`. Unfolding the three branches of
`bookBefore` and `Dated.before` gives, exactly for every natural `b`,

`min (T.before + 1) 29 = Dated.before b + 1`.

At `b = 0`, both sides are 29; at `b = 1`, both are 19; at every other
`b`, both are 13. These are exact evaluations of the definitions, not
measurements. Thus the entering `List.range` in `occurrences` covers
precisely the entering `Finset.range` used by `upperPair`. The exit
range in `tailQuiet` and `tailLoud` is `Finset.range (T.after + 1)`;
the occurrence emitter uses
`List.range (min (T.after + 1) (tailPoly B a m).length)`.
The written source length formula says membership in the polynomial
range is equivalent to the raw guard
`z ≤ a + m + forced B`. The remaining outer conditions of
`rawTailStep` are the same entering and exit range guards.

For fixed entering `a`, arrival `m`, and exit `z` in these ranges,
`emitted` is present exactly when its coefficient is nonzero and
`a + m + forced B - z ≤ T.hi`. The latter is the raw inner exit guard.
The emitted tag is the same Boolean test of `T.lo` and the exit gap
used by `rawTailStep`. If the coefficient is zero, the existing
`tailMaskCounts_sum_le` gives `quiet + loud ≤ 0`, so both raw count
components vanish; omitting that occurrence does not change the price.
This last application requires the canonical force bound
`T.force ≤ 4`, supplied by `modeForceFree_fst_le`.

Estimated Lean work is one branch calculation for the entering range,
one `tailPoly_length` rewrite for the exit guard, and one zero-count
lemma before the finite sum exchange. The source length theorem and
force bound still await their relevant shared VM verdicts. The full
sum exchange, normalization, and `RawPaid` remain open.

The first guard rewrite is now stated as `tailPoly_index_iff`: substitute
`tailPoly_length` and use natural-number arithmetic to turn
`z < tailPoly.length` into `z ≤ a + m + forced B`. Measured with
`python3 tools/build.py --source-size Uniform2752InteriorJointTailLaw`
after this addition, its closure is 751/1,000 entries and
2,715,480/33,554,432 bytes. This is a source measurement; the new
lemma still needs a kernel check, and it does not discharge the
zero-count or finite aggregation gaps.

### Zero-coefficient tail summands

Approach: remove exactly the summands omitted by `emitted` when its
polynomial coefficient is zero. Fix a physical block, an entering count
`a`, arrival count `m`, and exit count `z`, with canonical mask `B` and
`B.force ≤ 4`. The existing `tailMaskCounts_sum_le` says, for
`ql = tailMaskCounts M b B.support B.force a m z`,

`ql.1 + ql.2 ≤ radix b ^ (a + m + forced B + 1) *
  (tailPoly B a m).getD z 0`.

If the final coefficient is zero, the right side is exactly zero.
Both components are natural numbers, so `ql.1 = 0` and `ql.2 = 0`.
For either `t_side`, the numerator of the selected `rawTailStep`
summand is therefore `0 * p_rem ^ m * cap = 0`; its rational quotient
by `tailStepDen` is zero even if that denominator is zero. Any outer
guard can only replace this zero with another zero. Thus filtering out
this `m` in `emitted` preserves each quiet and loud physical sum.

Estimated Lean work: one zero-coefficient lemma for the two components,
then a rewrite of the selected `rawTailStep` summand and its guard cases.
The sum exchange and its `RawPaid` use remain gaps. This is an exact
argument from an existing theorem, not a measured build result.

### VM prerequisite proof repairs

Measured on the shared VM at queued SHA
`be451ba62ca9ba93bfb82f2e60496f1617d43a28`, job
`20270102T155016-Codex-Cedar-l32-tail-feecore` built 741 modules,
failed 13, and peaked at 6,609 MiB. The direct failures are in the
preexisting `Uniform2752InteriorJointWordTable` and
`Uniform2752InteriorJointGather` proofs, before `FeeCore` or
`TailCountsFit` compiled. This is not a verdict on either target theorem.

Approach for `WordTable`: replace three dotted proof projections that
the pinned elaborator rejects. The quotient bound is
`Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)`.
The conservation equality gives a weak inequality with
`Nat.le_of_eq`, then transitivity with the exit-mass bound.
The final rounded estimate uses `Nat.le_trans` explicitly. All three
replace the same chained inequalities, without changing a statement.

Approach for `Gather`: in the positive `keys` branch, `subst j`
consumes the `dest : e.h = j` hypothesis, yet the following `simp`
still names `dest`. Keep `j` and simplify with the two equalities
`h = j` and `e.h = j` explicitly. The original `pickSpec` and
`plusZero` argument is unchanged. Estimated edit size is under ten
proof lines across the two files; the rerun cost is unmeasured.
The worked arguments are the quotient/divisor inequality and the
single-key fee decomposition above; no new mathematical premise is
introduced. The two repairs and downstream module builds remain gaps
until a new shared VM run passes.

Measured after writing the repairs with `python3 tools/build.py
--source-size`: `WordTable` has 11/1,000 entries and 50,287 bytes,
`Gather` has 9/1,000 and 44,683 bytes, and `TailCountsFit` remains
768/1,000 and 2,775,398/33,554,432 bytes. These are static source
plans, not kernel results.
