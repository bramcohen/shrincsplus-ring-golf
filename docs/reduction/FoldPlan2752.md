# A smaller few-time proof using block products

**Design target 16,176,355 B**, compared with 34,612,900 B in the
[planned layer](RoleComparison2752.md) and 13,569,390 B assigned to
the accepted layer. The target requires all nine redesigns below and
is 2,606,965 B above the accepted layer. Holding the other roles at
23,542,484 B leaves room for only **10,011,948 B**. The combined
target still exceeds 32 MiB by **6,164,407 B**. Even matching the
accepted FTS size would leave 3,557,442 B to find elsewhere.

The generic fold is sound for monotone kernels. The hard part is
showing that histories with the same interface have interchangeable
future prices. [WindowProduct](WindowProduct2752.md) proves a sufficient
condition and gives two counterexamples to stronger shortcuts. No
extra μG is assumed here. Keep all old caps and stop a conversion when
its checked charge exceeds one.

## Questions for Bram

1. **Persistent ages.** May the common Window distinguish inherited age
   buckets from the fresh follow-alongs chosen locally? Incomplete has
   equal entry degrees but different seed values on two cuts. If ages
   cannot persist, require a reachable-state proof or keep the existing
   gap and carrier kernels behind the common fold interface.
2. **Choice order.** Is the local window allowed to depend on entry
   and remaining continuation? If so, compute the tariff matrix times
   that continuation and maximize by entry. A single continuation-free
   selector fails already on two exits. A shared choice across entries
   would need a joint menu.
3. **Rank and resource information.** Can supported rank, remaining
   quota and first-use masks be proved local once the Window is known?
   Start with no extra fields. If two reachable equal Windows disagree
   on a later tariff or legal menu, retain the existing Product proof
   pending a decision on a tagged state.
4. **Load parameter.** May q index the generated tariff and the entry
   distribution inside one theorem per width and kind? The existing
   Terminal operator takes q. Eliminating q from all coefficients needs
   a separate independence proof. Quantifying over q costs no source
   file per load.

## Shared core and first pilot

Use [BlockFoldGeneric](../../src/Uniform2754BlockFoldGeneric.lean)
and its reach_append checkpoints. At each width and kind, prove one
identity grouping entry arrivals by the post-thinning exit. Generate
all loads by a bounded traversal. Apply the order of
[BLOCK_STATE](../BLOCK_STATE.md) with an explicit outgoing flag.
Keep cap checks on the computed entry mix. Rounded signed contributions
need both rounding directions. Generate entries directly from tariffs,
with only sparse exceptions stored.

Start with [Terminal](../../src/Uniform2754BlockFold.lean), for which
terminal16, terminal32 and terminal64 already supply the six-step
examples at q = 6. Compare every generated row against those checks,
including the seed and the final mixture. Before scaling, test two
histories per proposed quotient class for differing projected rows and
then prove equality for all histories. A successful sample is insufficient.
For the carrier, foldTableStep and foldEqOfExact at 633220a2 already
express a backward computation through Rolling.Census. Prove the
projection before treating it as the same state as Terminal.

## Stages after the pilot, by projected bytes per work unit

A work unit is one independent proof or implementation milestone,
not a prediction of time. The last column lists the missing work.
Each row replaces a disjoint group of FTS files, including its tariffs.
No second credit for TrialUnion, RankReuse, replay removal or minifying.

| Stage | Existing B | Target B | Units | Saved B/unit | Scope and remaining obligations |
|---|---:|---:|---:|---:|---|
| Front and selection | 6,845,476 | 1,134,493 | 4 | 1,427,745 | Partial. Regenerate profiles, prove path coverage, group arrivals, verify menu prices. Folding alone does not replace the sieve. |
| Chain | 5,436,413 | 1,475,156 | 5 | 792,251 | Best direct fit. Generalize Warm and Terminal, implement age transport, connect Repair and Rim, check Late. Keep seeds and physical dominance. |
| FinalP and ProductScalar | 5,515,114 | 1,711,840 | 6 | 633,879 | Conditional. Need supported-state projection, rank lemma, quota check, guard, entry mix and stopped-tree induction. Reuse the numerical suffix only after this bridge. |
| Retained arithmetic, donor and rank packing | 3,637,490 | 1,294,379 | 5 | 468,622 | Indirect. Derive tariffs, share box inequalities, retain donor transport, verify packing and check aggregate comparisons. A matrix product does not establish pointwise arithmetic. |
| InteriorBand and InteriorFold | 1,583,554 | 666,321 | 3 | 305,744 | Partial. Group case transitions, prove per-case menu coverage, check joint tick sum. Keep the selected classification. |
| LargeFirst and HighSource | 1,874,430 | 1,017,303 | 4 | 214,281 | Carrier on complete dates. Keep contact proof, spill, exposure identity and final-date estimate. No inference from a flat schedule to a physical bound. |
| OrdinaryHistory and OutsideTriple | 1,613,817 | 952,501 | 4 | 165,329 | Mostly outside. Share cohort transition once certificate transport, history cover, exceptions and return bound are proved. |
| IncompleteD and LatePrefix | 848,793 | 597,820 | 3 | 83,657 | Existing monotone kernels. Need age encoding, seed transport, and a link to the actual numerical checks. |
| Cached execution and PairedLow/High | 695,072 | 490,830 | 3 | 68,080 | Residual replay only. Prove row equivalence, continuation interface and entry bounds. Keep surviving replay consumers. |

**Fusion has zero allocated bytes** because its removal is already
assumed. If that fails, reprice it before counting any fold saving.
Keep 6,562,741 B unchanged, including 1,367,676 B unwritten, ContactsPair,
RetainedConcrete, OutsideStored, LargeSweep, RimArithmetic, HeavySlot,
InteriorParam and all smaller unassigned roles. These cover contact,
physical, seed, boundary and assembly obligations. This conservative
remainder may overlap a future integrated proof and is a target for
a declaration-level review.

In particular [LateBlockFold](../../src/Uniform2754LateBlockFold.lean)
has a bank, a ceiling division, pad and full successor Window.
[IncompleteBlockFold](../../src/Uniform2754IncompleteBlockFold.lean)
has a Cut, group polynomials, seed and entry weights. Their monotonicity
results neither produce the banks nor validate archived arithmetic.
Keep exact local checks for nonnegative coefficients, signed rounding,
positive denominators and the final caps. A 50-bit mantissa is a
representation choice. It is not a proof that the bill fits.

## What the byte prices mean

These are engineering budgets, not a new measurement. The shared
272,971 B reserve counts generic, Terminal, carrier, incomplete and
late sources at 9,092, 10,708, 26,403, 8,762 and 6,782 B respectively
plus eight carrier-sized interfaces for generation, quotient, grouping,
choice, rounding, validation, checkpoints and billing. For each stage
the script budgets large physical bridges in carrier equivalents,
smaller proofs in Terminal equivalents and a separate KiB allowance
for seeds, exceptions and tables. For example Chain gets 28 large,
32 small and 384 KiB. These are explicit size targets. They do not
predict a theorem count. Halving or doubling all replacement allowances
puts FTS at 11,369,548 or 25,789,969 B. If only Chain, gap and first
succeed the layer is 29,816,514 B. Adding Product and Interior gives
25,096,007 B. Getting near the accepted size depends heavily on Front
and arithmetic redesign beyond the generic fold.

## Shell comparison by declaration names

The [accepted inventory](RoleComparison2752.md) contains none of the
five local names below. Its named interfaces suggest opportunities to
avoid exposing that intermediate object. Names and imports cannot
establish absence of equivalent mathematical work inside a proof.

| Our exposed object | Accepted interfaces to compare | Trial |
|---|---|---|
| installedPath2752_gates_pop, physicalReader | RedDetMain.real_le_det, Projection.projects, Projection.projected_mean | Try one projected cost lemma at the game boundary, keeping the installed distribution proof inside. |
| reassemble | RedProjEager.lookup_step, walk_step, sign_step | Transport only the scalar observable if no client needs the complete replica identity. |
| snapshotOfReturned | UnsentBind.extract, binding, Bind2Ht.chain_query, leaf_query | Export a single history witness at extraction if later obligations use only that witness. |
| CapReached | SkelSolution.paired_programs, certificate_of_open, J9Sec.certificate_of_tables | Keep the physical simulation local and expose its total charge once. |

No shell change is counted in the FTS target. The independent 445 kB
shell experiment in RoleComparison starts with the first two rows.

Run `python3 -I -B docs/reduction/scripts/FoldPlan2752.py DIR` on the
RoleComparison inputs. It checks the disjoint allocation, residual
and staged arithmetic.
