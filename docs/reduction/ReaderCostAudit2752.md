# Cost of the large certificates in the security closure

Source snapshot `ddd821365`. Proposal only. No modules changed or built.
The ranked inventory has 9,671 modules and 542,586,301 source bytes.
Times are sums of recorded best seconds on the indicated modules only.
There are no post-change timings. Counts below describe demanded checks
and explicit generator loops, independent of the kernel's internal caching.

| Family | Baseline | Proposed reduction |
| --- | ---: | ---: |
| RimArithmeticFusion Trim blocks and trees | 318,095,477 bytes | 312,367,751 bytes |
| Fusion depots Early34 and Late34 | 5,676,053 bytes | 5,674,114 bytes |
| PairedLowProfile low and wide right sides | 43,119,213 bytes | 43,118,541 bytes |
| Load16A through Load21A | 4,205.02 s, 244,200 poly requests | 16,764 distinct per-module requests |
| Product StepG | 13,899.63 s on 24 of 37 modules | 23,809,056 reflexive comparisons removable, 3,627,813 guard lanes reducible to 664,734 |

The three source substitutions save 361,160,406 bytes in memory. They
leave 181,425,895 bytes, still 147,871,463 above 32 MiB. This comparison
holds surrounding proofs fixed to isolate the data cost. It excludes
any proof edits, extra checkpoint wrappers and import pruning. Source
bytes are distinct from generated expression size and runtime. In
particular a direct definition may shift work to a downstream checker.

## 1. Remove repeated encodings at the sum nodes

For every excluded Fusion Trim block and tree the audit script counts
these substitutions using the existing checked expressions.

* 2,714 rank lists `a0,a1` become `compact p0, compact p1`.
* 1,357 pairs replace the list `both` and decoder `bothAt` by the
  two-term sum on the left in okSmall. Keep the two actual prune
  parameters. They need not agree.
* 516 sums replace `finalTable` and its decoder by the expression on
  the left in check, retaining summand order and parenthesization.
  Blocks of two, four or six and higher tree nodes can use the same rule.

A pair's old numeric witness is only used to establish equality to the
two pruned terms on the demanded triangle. Define the answer by those
terms. In sumSmall replace the extraction from pairSmall by reflexivity
at the pruned sum, then use the existing quiet, compressed_eq and
weight rewrites to obtain equality to run. Keep includes, grouped and
fits. At a tree join the pointwise witness of the addition is now rfl.
No agreement outside the demanded triangle is necessary for Chain.
Preserve the final comparison to the externally required bound.
Deleting all evaluations including that comparison would be unsound.

At each depot move the table declaration before store, define
`store : Shelf := shelf n w table` and use `fun _ _ _ _ => rfl` for
available. The late trim_shelf and early enumerated equality were
certifying precisely this projection. Check downstream reductions on
the required domain. Never assume the old out-of-domain zero defaults
for the new function.

**Preventing recomputation.** The formula version is a size baseline.
For runtime keep one evaluated checkpoint per *consumed* batch (a full
triangle for late, c<6 for early). Build the vector once by row-major
tabulation of the actual expression, then check that candidate against
the expression once on the demanded cells. Use the existing checked
bank pattern and separate its equality theorem from downstream uses.
A candidate computed during elaboration still needs this check. Prefer
the smallest cut where several consumers share a result, leaving
single-parent addition nodes symbolic. The first pilot should include
a complete consumer of a late six-pattern block. Timing only a now
reflexive sum would hide work transferred to the consumer.

## 2. Profiles

In PairedLowCompact.Verified the low and broad outputs are already
specified by equality. For b=7 or 9 replace each low and wide body by

    fun k d i => (capital registered 16 b k d flag i,
                  slab registered 16 b k d flag i)

using false and true respectively. The byte count uses one line and
the literal b. The 17/28 split and branches of data can remain.
Low and wide verification on their stated domains is reflexivity.
Use a shared checked profile at the many downstream Run consumers.
For high the old requirement is coversMatrix, an envelope, so this
substitution would not follow. Keep its 9,766,769 RHS bytes in the
estimate. [Gate plan T1](../Uniform2754GatePlan.md) already describes
a raised envelope candidate and its separate test. Compare against
that route before putting effort into a second implementation.

## 3. The 830-byte Load modules

[Host](../../src/Uniform2754Host.lean) elaborates earlyTables 16 q by
running Suggest.eval, producing the trees for the entire recurrence,
including later phases. The explicit w0 test in A checks only the
first uniform tree. The cost of constructing the other trees is
already incurred before their tests. Splitting the w0 theorem alone
would leave this work intact. The inventory has no internal timing
split between tree construction and w0.

At q=16 through 21 the argument lim is 10. In each load the ten F
trees ask for 121 keys at j=1, 891 at j=2 and 4,961 at each of j=3
through 10. The key includes tx and separates k and x. In contrast
`poly` depends only on (n,y,z,ty,tz,p,D), where n=q−k−x−y−z and
p,D are num and den at width 16. Cache the coefficient triangle
under that exact tuple throughout one Suggest.eval. This removes
227,436 polynomial constructions over six loads. Do not reuse
quickStep itself on this quotient, since busy and the F address
still use the other fields.

There is a second independent saving. Put L=D/2048, H=D/1024 and

    Y(t) = (1+Lt)^(y−ty) (1+Ht)^ty
    Z(t) = (1+Lt)^(z−tz) (1+Ht)^tz (1+pt)^n.

Then for a+c ≤ 6 the exact coefficient requested by quickStep is

    ∑ i=0..c  Y[i] Z[a+c−i] choose(a+c−i,a).

Indeed the old polynomial is Y(R^29) Z(R+R^29), R=2^720.
Expand the latter binomial and collect the coefficient of R^(a+29c).
Its two exponents are each at most 21, so no distinct pair aliases.
Every coefficient is at most the sum of all coefficients, bounded by
(1+2·1920)^21 < 2^256. Thus neither the original base nor a new
256-bit univariate lane carries. Multiply the separate seven-lane
naturals by 1+b·2^256 and mask to 1,792 bits after each factor.
Higher degrees cannot return to a lower degree. No bivariate stride
reduction is needed. The original maximum exponent index can reach
29·21=609. The quickStep loops never need degree above six.
Do not truncate broad or rare to degree six.

The script independently multiplies linear factors in the bivariate
total-degree-six quotient and verifies every one of the 28 requested
coefficients on all 6,214 distinct shapes in the six loads. First
pilot this change only in the candidate calculation. Leave Tree.test,
cached, phaseNext and the original Integer recurrence untouched. A
different candidate cannot pass unless it meets the same kernel tests.
If the later phase checks need the same speedup, prove the displayed
coefficient identity first and rewrite only at the bounded indices.

## 4. StepG

[CellCommon](../../src/Uniform2752FinalPProductCellCommon.lean) uses
`pairLane tp 0 = tp.1` and for positive r reads 144-bit field r+3
of tp.2. In checkWellFormedAt the field equality at k=4 through 51
has right side pairLane at k−3, hence the very same field. Prove it
once by splitting k<4, 4≤k<52 and 52≤k. Enumerate only the two end
ranges. There are 496,022 supported rows across the 37 StepG modules
in the inventory. This takes the padding loop from 35,713,584 to
11,904,528 scalar comparisons.

A further candidate check uses B=2^144, T=tp.1 and A=tp.2 mod B^72.
Require T<B, A mod B^4 = T·rep144 4, and
A / B^52 = fieldAt 144 A 51 · rep144 20. Uniqueness of base-B
digits proves all 24 end equalities. For monotonicity let X be the
48 digits at positions 3 through 50 and Y those at 4 through 51,
both rebased to zero. Set M=(B/2)·rep144 48. When the top bits of
X and Y vanish, each lane of M+X−Y is in [1,B−1]. No cross-lane
borrow occurs and the result masked by M equals M exactly when all
48 inequalities hold. Use the old comparison loop as fallback if a
top bit is set. These optional changes are outside the savings above.

At date 11 buildGuardBank uses q and capN but no width. In guardNumWith
the arrival distribution uses h,w and q−k−(x+y)−h−w, and guardDen
also depends only on this quotient of the state. At capN=9 the 2,001
supported states collapse to 714 keys (k,x+y,h,w). Construct a shared
date-11 bank per q. Certify guard and well-formedness only on the
representatives (k,x+y,0,h,w). Either use that index in the getter
or check equality of the two packed naturals at each old rank against
its representative. Transport the guard inequalities by congruence
of arrivals, guardIdx and guardDen. The second implementation leaves
the consumers' rank convention unchanged. Prove the rank mapping
with rank_state_inv and supportedB_iff. The unsupported rank k=9
is never charged. The 37 cells have 19 distinct q values, giving
37·2001·49 versus 19·714·49 guard tests, plus the cheap mapping checks.
The padding and guard reductions are counted separately. Neither
claims an elapsed-time ratio or a reduction in the other step modules.

## Reproduction

Run the read-only [counter](../../tools/reader_cost_audit.py) with the
ranked closure TSV and the directory of excluded Lean sources as its
two positional arguments, using Python with `-I -B`. It checks byte
lengths, constructs replacements only in memory and reads the StepG
headers on the checkout. Output SHA-256 for this inventory is
`a068b4b8298e1eead47eaf0659f58f4e73ea9736aad4c7e3286f51fb68d40a44`.

## Transcription handoff and unchanged interfaces

Use the following as acceptance tests for each independent change. The
savings above do not depend on combining them. In a later validation
compare both the changed module and its consuming chain, with peak memory,
elapsed time, generated source bytes and the axiom reports for the same
terminal declarations.

1. **Fusion.** Keep Depot.available on the existing domain, pair
   `link : Chain … batch answer`, block and tree
   `certified : Chain … support answer` and the exact dropped and taken
   route lists of `segment`. In particular Late34TrimTree500At0N48.segment
   still takes 48 from offset 0 of Adaptive.Support500.routes with demand
   c+h+Adaptive.loss (0,0) ≤ n and scale 56. Early34 still uses scale 179
   with c<6. The names answer and store denote new implementations.
   All consumers must either use Chain at the same demand or have their
   own numeric check replayed. Replace internal pairSmall and sum_ok
   enumeration by direct equality of the selected expressions. For an
   evaluated checkpoint retain the enumerated equality on that interval.
   Test one six-route block, its containing tree and the first numeric
   consumer before committing to a checkpoint depth.
2. **Profile.** Keep `checked : Verified b Q D data` at each actual
   parameter triple. Preserve the high coversMatrix checks, caller
   `verified : RaisedChecks` and the exact `primaryLowClosed` conclusion
   `Ledger2754.charge (smallBill pairedRate) ≤ 2786815191/10^6`. Test the
   28B9 profile and a Run consumer using broad data. A fast profile
   definition alone is insufficient.
3. **Load.** Restrict the host shortcut to u=16 and 16≤q≤21 and to
   Suggest.keys. Preserve tree shape, key order, fetch offsets and every
   test against the old functions. Keep each Load module's `result`
   equalities for finishAt and `sizeAll` safety conjunction. Start at
   Load21A, follow the same data through Stage1, Join and Sizes. Do not
   assume the coefficient width estimate outside the stated branch.
4. **StepG.** Leave checkWellFormedAt and checkGuardAt as specifications.
   For a fast predicate prove, uniformly in the bank inputs,
   `fast r = true → original r = true`. Lift to checkRange with
   checkRange_zero and checkRange_of_forall. For the shared guard prove
   equality of the packed pair to the checked representative at each
   supported rank, with guardNumWith and guardDen invariant as in §4.
   Keep `wf_ok_all (j : ℕ) (hj : j ≤ 11)` over all 2002 ranks,
   `guard_ok` over all 2002 ranks, gBankQ and radBank equalities and
   receiptOfCellChecks unchanged. Test the two widths at q=12 together
   so the second load actually reuses the first proof.
