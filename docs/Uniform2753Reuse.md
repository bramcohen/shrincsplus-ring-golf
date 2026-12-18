# Shared Lean proofs for 2,753 bytes

The [current upstream entry](https://github.com/Layr-Labs/shrincs.golf/tree/48c0c254e9db60f68d479a0041b0ae739710ee9c/submission) has S = 2,754 and A = 159,068. Its [tree shape](https://github.com/Layr-Labs/shrincs.golf/blob/48c0c254/submission/ShrincsGolfCandidate/Match/SearchShape.lean#L15) and [fold row](https://github.com/Layr-Labs/shrincs.golf/blob/48c0c254/submission/ShrincsGolfCandidate/S54F/Fold.lean#L16) carry parameters into common proofs. Its [checkpointRows](https://github.com/Layr-Labs/shrincs.golf/blob/48c0c254/submission/ShrincsGolfCandidate/S54W/Decoded7.lean#L103-L120) computes proposed intermediate states inside Lean, keeping selected checkpoints. The [load 19 usage](https://github.com/Layr-Labs/shrincs.golf/blob/48c0c254/submission/ShrincsGolfCandidate/S54W/Fast19.lean#L10-L23) still checks specific transitions.

## How to add a case

1. Keep the problem definition and proof of the general rule in one file. State the theorem for all legal parameters. Make the numerical checks explicit arguments.
2. Supply small input data for the instance. When a value can be computed from the inputs, compute it in Lean and check it against the defining relation. The output of a generator alone earns no price credit.
3. Keep module boundaries where they limit peak memory. Combine short independent proofs when measuring the final import closure. Run the same test with the same inputs before comparing CPU time and peak RSS.
4. Check the old and new public statements on identical inputs, including shortened paths and partial tables. Recheck downstream proofs after changing imports.

## Measurements and scope

- [Reusable.checked](Uniform2754ChainPrefixProofReusable.lean) handles all row lists, including incomplete caches and repeated keys. Omitted rows use the source formula. The [ten-row instance](Uniform2754ChainPrefixProofReusablePilot.lean) is 1,460 bytes versus 2,534 bytes for the original case split. A separate 1,289-byte helper is shared across instances. On this machine the two instance checks used 19.92 and 20.59 CPU seconds respectively. The extra helper took 20.63 CPU seconds once in a separate process. These numbers measure table assembly, excluding the numerical certificates common to both.
- [Levels](Uniform2753Levels.lean) supplies the data source and the cost proof together. [Compact](Uniform2753Compact.lean) instantiates the first three trees, including both branches of HT1. Counts are 255/511, 247/991 and 255/511 for charged joins and total joins. HT3 uses a different search and retains its own top proof.
- [LateCount.Make](Uniform2754ChainLateProofMake.lean) proposes the two late tables from the height and expected node count. The soundness argument comes from [check and sound](../src/Uniform2754ChainLateProofGraph.lean). The original data sources total 8,244,017 bytes. Only count the saving after the row checks and both final results have passed.
- The development inventory contains experiments, alternative proofs, earlier designs and separate worker files. Its size is not a submission estimate. Count files and bytes again on the final import closure, including images and directories, against [the submission rules](https://github.com/Layr-Labs/shrincs.golf/blob/48c0c254/RULES.md#L238-L247).

## Load six

[Gather.combined](Uniform2754ChainFootprintGatherSource.lean) connects Amine Khaldi’s packed calculation to the original sum for every valid read. [ReadAll](Uniform2754ChainFootprintReadAll.lean) specializes this to all 560 reads of one load-six table. With total degree w there are w+1 possible splits and w+1 allowed counts, across four flag pairs. Hence the total is 4 × (1² + … + 7²).

| Check | CPU seconds | Peak GiB |
|---|---:|---:|
| Six common modules, combined CPU and largest peak | 148.90 | 7.55 |
| Directly compare two cases covering 32 reads | 46.40 | 9.16 |
| Apply the common proof to all 560 reads | 26.08 | 7.50 |

These timings include imports. The general proof uses the existing checked deck. Its instantiation does not produce the numerical inputs for a new deck. The separate [21-row certificate](Uniform2754ChainPrefixProofLowSix.lean) uses the same typed row helper as the ten-row pilot. Only the selected rows are materialized. Remaining entries retain their mathematical definition.

## Earlier size estimates

The [previous size model](Uniform2754ChainFootprintMixed.md) already assumed compact geometry using [SmallGraph](Uniform2754ChainLateProofSmallGraph.lean). Do not add the 8.24 MB reduction again to that forecast. The live development import through LateProofMoment still used expanded data at the start of this comparison. Compare the two compact versions on the same heights before choosing the final import.

## Geometry choice

| Method for heights 10 and 11 | Source bytes | CPU seconds | Peak GiB |
|---|---:|---:|---:|
| Expanded | 8,254,765 | 441.88 | 10.54 |
| Earlier reverse order | 8,403 | 145.07 | 7.03 |
| Postorder with a shared chunk proof | 7,291 | 215.03 | 7.18 |

Both compact versions reproduced the 9,172 rows and the final values. CPU measurements include module startup and imports from separate development runs under varying machine load. The earlier version also handles heights 2 through 9. Retain the existing [packaging choice](Uniform2754ChainFootprintFamilies.py). A separate replay of the moment and mixture theorems passed after substituting SmallProfiles for Profiles in LateProofMoment. The full submitted closure still needs replay.

### Opening and shared imports

The shared opening uses three tables for seven positions. Positions 2 through 6 reuse the middle table. The first check covers load 7 at width 16. A checked price with an assumed opening value is tracked separately from a proof of that value.

The alternative SlimResult proof passed. It saved 24,883 bytes for the isolated result but added 137,669 bytes across the first twelve prices because other imports still need the legacy tables. Keep the original path for the combined build. These measurements count transitive project source files once.

### Opening arithmetic and memory

The first load-7, width-16 trial used 2,569 input rows at stage seven. The direct evaluation of the first 64 rows at stage six reached the 15 GiB guard. Replacing the raw coefficient calculation with [a table calculated in Lean](Uniform2753MiddleSplit.lean) passed the 64-row arithmetic at 8.04 GiB and the 512-row arithmetic at 8.85 GiB. This verifies the calculation with the proposed coefficients. Separate proofs must still certify those coefficients and connect the page to the other stages.

Both tests have the same two literal pages. They are benchmarks. A submission cannot store all the intermediate data this way. The [state counts](Uniform2753StateCounts.csv) total 11,514,258 across the first seven stages. Run `python3 -B uniform2753_opening_cost.py --count` to recount from the compressed input. The CPU difference between the tests was 8.43 s for 448 extra rows. Startup, machine load and differences between rows can distort this comparison. A full-page test is needed before extrapolating.

The memory report uses [successful checks](Uniform2754ChainProofMetrics.csv). Above 11 GiB, retain passing modules under the 15 GiB limit and select a lighter concurrent job. [Pairing list](Uniform2753Pairing.csv) gives the measured peak for each such check. Failed trials stay out of the pass count.

### Submission audit, 16 December at 09:16 PST

No clean end-to-end replay exists. The arithmetic check of all 2,569 rows in the stage-six pilot passed at 12.50 GiB with 66.29 CPU seconds, including process costs. The 512-row test took 77.82 CPU seconds. These are separate runs with variable startup and import costs. Their timings do not give a reliable marginal CPU cost. The complete-page result uses proposed coefficients and a supplied continuation. No complete upper-load price is counted from it.

The [projection script](uniform2753_projection.py) walks imports, counts a module once per view, substitutes the earlier compact tables, strips comments and groups modules. The aggressive column also estimates savings from shortening the most frequently used names. Neither transformation has a clean verification result in the final layout.

| Included sources | Grouped bytes | Aggressive bytes |
|---|---:|---:|
| Earlier selection rerun | 35,429,580 | 32,720,771 |
| Selected 2,753-byte modules with their imports | 39,821,905 | 36,931,797 |
| Union of both selections | 43,606,454 | 40,370,382 |

The narrower new selection starts at Pooled, Invoice, TopStorage, Regions, TwoTables, OpenJoin, Checkpoint, PrefixSum and the five ScalarJoint batches. Its imports include superseded work. The union adds the wider service and earlier proof targets. Both selections omit unfinished work. The excess over 33,554,432 bytes is 3,377,365 bytes for the narrower selection and 6,815,950 bytes for the union even with aggressive shortening. Prune whole unused declarations before expanding large arithmetic tables.

At 09:15 PST the 4,061 successful module records summed to 30.59 CPU hours across separate development builds including imports, alternatives and experiments. This figure cannot be converted into a submission time by dividing by two. A final replay needs both a dependency-pruned package and the outstanding proofs. The verifier permits ten hours on two CPUs sharing 24 GiB.
