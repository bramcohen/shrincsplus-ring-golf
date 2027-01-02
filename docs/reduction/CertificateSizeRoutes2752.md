# Proof routes for the certificate size gate

Keep the image, the certificate type, and every numerical cap listed
below. All five proposals target 0 μG change. A route receives credit
only when it proves the same endpoint and reduces the paired S2
package with the pinned checker.

These are screening estimates in decimal MB. At bundle revision
`a466b0d9b` I counted Git blobs whose names match the prefixes below.
The families include files outside the retained root. For a sensitivity
range, assume 35–65% of each family's raw bytes are retained and
60–80% of those bytes go away, then subtract the indicated replacement
budget. These fractions are scenarios. They give neither packed
measurements nor additive savings. For scale, the same named families,
concatenated and compressed with zlib-9, are 5.96, 2.00, 2.61, 2.09
and 0.28 MB respectively.

| Route | Screening saving | Lean work and risk |
|---|---:|---|
| **Interior joint bound from a weighted transition certificate.** Replace the independent matrix, sieve and checked value families with inequalities for the aggregate consumed by `certificate_joint`. Keep the physical `SourceCheck` witnesses and prove `2^20 * totalCost exactRows ≤ 2530580843` directly. Use an exact quotient only where the original transitions and weighted boundary agree. | **3.0–9.8 MB** from 19.72 MB raw under `Uniform2752Interior{Band,Pair,Joint,Param,Fold}`, with 0.5–1.2 MB replacement. | High. Prove one aggregate transfer theorem, validate exact multiplicities and make the numerical checker sparse. Pilot a small current pair and a high-load pair before replacing anything. The physical source comparison and clean kernel time are both risks. |
| **Uniform retained-rim bound by interval and residue classes.** Replace width/date-specific frontier proofs with a single bound parameterized by load and checked endpoint classes. Carry the existing wrap, first-live, and unfinished-boundary contributions explicitly, and prove the same terminal and retained inputs of `certificate_of_final_rows`. | **1.2–3.9 MB** from 7.84 MB raw under `Uniform2754{PairedHighQ,RimArithmetic,ChainRadiusProofJoint}`, with 0.2–0.45 MB replacement. | High. Prove monotonicity inside each class from the recurrence, including boundary offsets. The pilot should choose the load with least slack and check equality at adjacent interval boundaries. If many cells require singleton classes, the saving contracts. |
| **Direct heavy bill from a coupled upper recurrence.** Replace the four separately retained certificates with a joint scalar upper bound for the downstream `10^6 * largeBill coreHeavy ≤ 71358/100`. Keep contributions from sweep, first, middle and final dates, but certify their weighted sum with one recurrence and boundary data. | **0.9–3.0 MB** from 6.05 MB raw under `Uniform2752{S1b,Sweep,Retained,LargeFirst,LargeFinal}` and `HeavyFinalDate`, with 0.15–0.4 MB replacement. | High. Extract the exact four weights from `HeavyInputs.hH1` and show the aggregate checker bounds them jointly. Pilot sweep and the 17 high loads. Separate accounting is easier to audit, so preserve a lemma explaining each component's contribution. |
| **Backward certificate for the late weighted total.** Check `lateSum ≤ 1144` by local inequalities on pooled states, using exact terminal values for the difficult end states and upper potentials elsewhere. This can retire auxiliary point-value certificates whose only consumer is the weighted late total. | **0.7–2.6 MB** from 5.22 MB raw under `Uniform2752Late*`, `LateDirect*`, `FastEnd*`, and `Uniform2754ChainLateProofDpWeighted*`, with 0.15–0.35 MB replacement. | Medium to high. Start with the existing zero-table low loads, then test the hardest high load. Potential checking needs to stay cheaper than recomputing every trajectory. |
| **Share a symbolic RV64 segment proof across implemented blocks.** Prove one trace checker sound for parameterized segment entry, exit, writes, calls and cycles. Give it the existing image and the small per-block contracts. Replace repeated instruction-by-instruction tactic proofs with checked descriptors, keeping the loop invariants at block boundaries. | **0.15–0.6 MB** from an initial 1.29 MB raw screen of `SignLogCap{Walk,Moment}*`, `Top2752KeygenTie*`, `SignPack*`, and `VerifierTyped*`, with 0.06–0.12 MB replacement. | High. Pilot a block with both a memory effect and a query. Prove its existing contract on the same image. The checker must handle symbolic state, so stripping or regenerating closed literals alone will not exercise the hard part. |

For the aggregate recurrences, one reusable proof pattern is a family
of backward potentials. If nonnegative states satisfy
`r_(t+1) ≤ K_t r_t + b_t` componentwise with nonnegative `K_t`, check
`φ_t ≥ K_tᵀ φ_(t+1)` and a nonnegative terminal potential dominating
the payoff weights. Taking inner products and summing yields the
same endpoint bound from `φ_0 · r_0 + Σ_t φ_(t+1) · b_t`. For an
upper recurrence the nonnegativity of every intermediate potential
is a required check. This permits local certificates and exact
integer arithmetic by clearing denominators. The proof has to
establish that the chosen state retains the information needed for
the physical recurrence. A numerical fit by itself does not
establish that fact.

The first pilot should target the interior route. It has the largest
screened body of source and a standalone endpoint. An exact S2
before/after pair is needed after the pilot, followed by a clean
checker run for time and memory. The current screen does not account
for the complete size shortfall.
