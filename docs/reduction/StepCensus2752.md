# Proof steps for security at 2,752 bytes

**4824 steps** on the route from the fixed image to an unconditional security theorem and the three resource checks.

**Milestone A reached. Working toward milestone B.** 335 steps at stages 0–1 still block it.

A requires every step at stage 1 or higher, B at 2, C at 3 and D at 4. D means all paper arguments have been audited.

| Milestone | A | B | C | D |
|---|---:|---:|---:|---:|
| Blocking steps | 0 | 335 | 985 | 2,092 |

## Resource totals

| Resource | Gate | Allocated | Reserve | Measured scope | Verdict |
|---|---:|---:|---:|---|---|
| Source | 32 MiB | 27,852 KiB | 4,916 KiB | 53,042,366 B · S | serious |
| Clean build and replay | 36,000 s | 30,600 s | 5,400 s | 142,875 serial s · C | serious |
| Memory without swap | 24 GiB | 20 GiB | 4 GiB | 15.8 GB single process · C, group not measured | redesign |

[S and C](ResourceLedger2752.md) refer to a projected source manifest
and a partial queue run. Neither measures the final closure. Allocations
are planning targets. Sum sibling allocations only. Each worker has
10 GiB with two concurrent workers. Memory is reused across families.

| Stage | Evidence | Steps |
|---|---|---:|
| 0 | Unresolved stub | 0 |
| 1 | Approach known | 335 |
| 2 | Estimate or numbers checked | 650 |
| 3 | Paper written | 1107 |
| 4 | Paper audited | 478 |
| 5 | Lean written | 1501 |
| 6 | Lean validated on main | 753 |

| Risk of restatement | Steps |
|---|---:|
| low | 2816 |
| med | 1549 |
| high | 459 |

## Coverage by section

The last column counts rows at stages 1 through 5 with no children. These require review for a direct computation, a published reference or further premises. Stage 0 stubs are counted separately.

| Section | Steps | Stubs | Written (5) | Validated (6) | High risk | Terminal at 1–5 |
|---|---:|---:|---:|---:|---:|---:|
| 0. Scope | 1 | 0 | 0 | 0 | 1 | 0 |
| 1. Security and its inputs | 773 | 0 | 152 | 445 | 95 | 273 |
| 2. Physical cache and menu | 331 | 0 | 192 | 0 | 7 | 223 |
| 3. Heavy bill | 517 | 0 | 196 | 25 | 24 | 375 |
| 4. Measure and lookup | 495 | 0 | 140 | 0 | 138 | 265 |
| 5. Nonce, injection and verifier release | 591 | 0 | 256 | 3 | 43 | 441 |
| 6. Retained, interior and late bills | 719 | 0 | 81 | 273 | 43 | 349 |
| 7. Image and signer | 478 | 0 | 350 | 7 | 42 | 365 |
| 8. Payment and ring read | 147 | 0 | 107 | 0 | 11 | 119 |
| 9. Comparisons between trials | 102 | 0 | 14 | 0 | 53 | 78 |
| 10. Source size | 230 | 0 | 7 | 0 | 0 | 201 |
| 11. Checking time | 225 | 0 | 3 | 0 | 2 | 199 |
| 12. Peak memory | 215 | 0 | 3 | 0 | 0 | 193 |


## Reading the census

The main snapshot is `9b5586cc3`. [SecurityClose2752](../../src/SecurityClose2752.lean)
still takes R, hM1, hH1 and hkg. The goal in row 1 supplies them all.
[SecurityBands2752](../../src/SecurityBands2752.lean) supplies the keygen
floor and selects the retained, joint and late inputs. The image switch
is a prerequisite to using the signer witnesses on that target.

Each row counts one statement or one required input. Its stage tracks
that statement alone. A validated implication can still have unsupplied
premises. An unresolved terminal row marks work to investigate. Only a
validated theorem, a published reference or a direct computation closes a
branch. Shared inputs are listed at their
consumer interfaces and their construction is grouped by supplier.

The parent column records consumption, including edges across sections.
Size estimates the remaining paper work. S is under one page, M is one
to three pages, and L is more than three. Risk concerns the truth of a
statement as written, independently of how long validation might take.

The reader inputs follow [physicalReader](../../src/Uniform2752ReaderPhysical.lean),
[Reader2752](../../src/Uniform2752SecurityImages2752.lean),
[gridBounds_of_place_pop](../../src/ReaderPopulation2752.lean) and
[ReaderGateP](../../src/ReaderPlace2752.lean). The R2 comparison
stops at the old cap. HT0 can request 898,520 despite the old 761,952
cap. The menu comparison concerns a partial probe because changing a
selected zero can change the full trace.

## Scope of the common rule

[ReaderGrid](../../src/ReaderGrid2752.lean) requires hΔ on every usable
exterior and both key halves. It has no Gen exception. Equality on the
queries in a run would leave a gap. Two functions can agree on the sole
queried input and differ on a second input, so they cannot be the same
field of Deep. Section 9 therefore compares all eight fields of
[Deep](../../src/Uniform2752CoupledDeepRule.lean). For the other field
it suffices to compare the output of [gateOther](../../src/Uniform2752CoupledGate.lean)
at every argument. Equality of entire installed tables is unnecessary.
The [common gate comparison](CommonGate2752.md) uses the placed
route. It takes the shared grid as an input. The site construction,
physical facts and population law are separate obligations in 1.1.1.13.3.8.

## Counting the completed cells

The X0 inventory follows [LeanRemaining](LeanRemaining2752.md) and
[the checklist](../CHECKLIST.md). The 40 Product rows in 1.6.2 come from
the numbered rootCostV declarations in RootCostV2N, V3N and V4N.
Each has its own quota and hGV2 bank comparison. Load 6 at width 16
uses supported states. The other 39 use bank equality. The 44 remaining
pairs in the three widths and 28 loads specialize the two generic
[aligned bounds](../../src/Uniform2752FinalPProductAssemblyStore.lean).
The 33 chosen Product pairs each contribute three
[readout inequalities](../../src/Uniform2752ColumnsTBoundsCells.lean).
These are instances of proved statements. Counts do not measure files,
independent proofs or build time.

## Resource checks

The [gate plan](../Uniform2754GatePlan.md) specifies 32 MiB total,
8 MiB per file and 1,000 entries including directories. Build, export
and kernel replay share 36,000 wall seconds on two CPUs and a 24 GiB
memory cap with no swap. Section 12 tracks both individual module peaks
and the concurrent verifier group. No complete
measurement of the integrated closure is available. The projected
Product graph at `a647c8cea` contains 38 ChainBins modules.

Use one clean checkout and one root manifest for all three measurements.
Compare generated files to the committed digests, resolve imports to the
deployed paths, sort and deduplicate paths, and count raw bytes and parent
directories. Check the maximum file size separately. For each bundled
module compare its imports, exported names and axiom reports with the
unbundled version. Count redirects and common decoders once.

For time and memory, separate clean jobs from cache hits by matching the
manifest to the successful module reports. Compare module costs only on
the intersection. Use elapsed time from clean build start to successful
kernel replay for the wall limit. Measure the verifier group peak in the
same run, including mapped files. Inspect swap and out-of-memory events
and require successful exits in all phases. A failed or missing module
leaves the measurement open. A method at stage 1 supplies no measurement.


## 0. Scope

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 0 | Accept one fixed 2,752-byte image and its closed security proof under all three resource limits | — | 1 | astra-w23 | high | L | [LeanRemaining](LeanRemaining2752.md) |

## 1. Security and its inputs

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 1 | Supply Alias29.U2752.images2752_security with no remaining named inputs | 0 | 1 | astra-w23 | high | L | [SecurityClose2752](../../src/SecurityClose2752.lean) |
| 1.1 | R — construct Reader2752 a Q uniformly for every admissible adversary and budget | 1 | 1 | astra-w23 | high | L | [Uniform2752ReaderPhysical](../../src/Uniform2752ReaderPhysical.lean) |
| 1.1.1 | Instantiate the physicalReader binder list with one record, tag space and grid | 1.1 | 5 | astra-w23 | med | M | [Uniform2752ReaderPhysical](../../src/Uniform2752ReaderPhysical.lean) |
| 1.1.1.1 | low — introduce 380724 ≤ Q | 1.1.1 | 5 | astra-w23 | low | S | [Uniform2752ReaderPhysical](../../src/Uniform2752ReaderPhysical.lean) and [SecurityClose2752](../../src/SecurityClose2752.lean) |
| 1.1.1.2 | hi — introduce Q−2 ≤ 2^127 | 1.1.1 | 5 | astra-w23 | low | S | [Uniform2752ReaderPhysical](../../src/Uniform2752ReaderPhysical.lean) and [SecurityClose2752](../../src/SecurityClose2752.lean) |
| 1.1.1.3 | Dm — fix one finite domain for the adversary, machine and replacements | 1.1.1 | 3 | astra-w23 | med | M | [ReaderRowsLog](ReaderRowsLog2752.md) |
| 1.1.1.3.1 | domain or hDm — show runDomain2752 a ⊆ Dm | 1.1.1.3 | 3 | astra-w23 | med | M | [ReaderRowsLog](ReaderRowsLog2752.md) |
| 1.1.1.3.2 | sites — include the retained machine queries | 1.1.1.3 | 3 | astra-w23 | med | M | [ReaderRowsLog](ReaderRowsLog2752.md) |
| 1.1.1.3.3 | covers — certify the retained-transfer coverage | 1.1.1.3 | 3 | astra-w23 | med | M | [ReaderRowsLog](ReaderRowsLog2752.md) |
| 1.1.1.3.4 | Relate logDomain to the final image domain | 1.1.1.3 | 3 | astra-w23 | med | M | [ReaderRowsLog](ReaderRowsLog2752.md) |
| 1.1.1.4 | Rows — install Ut, Us, Ub and Uo in a single layoutDeep Dm | 1.1.1 | 5 | astra-w23 | high | L | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.1 | Ut — freeze the top row without reading the exterior raw table given the common Calls data and book inclusion | 1.1.1.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.1.1 | E — choose the retained input type | 1.1.1.4.1 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.1.2 | enabled — define the activation predicate | 1.1.1.4.1 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.1.3 | e — define the input record | 1.1.1.4.1 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.1.4 | zeros — define completed-zero witnesses | 1.1.1.4.1 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.1.5 | enabled_hi — agreement on Hi preserves activation | 1.1.1.4.1 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.1.6 | e_hi — agreement on Hi preserves the input record | 1.1.1.4.1 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.2 | Us — freeze the suffix row without reading the exterior raw table given the common Calls data and book inclusion | 1.1.1.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.2.1 | E — choose the retained input type | 1.1.1.4.2 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.2.2 | enabled — define the activation predicate | 1.1.1.4.2 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.2.3 | e — define the input record | 1.1.1.4.2 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.2.4 | zeros — define completed-zero witnesses | 1.1.1.4.2 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.2.5 | enabled_hi — agreement on Hi preserves activation | 1.1.1.4.2 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.2.6 | e_hi — agreement on Hi preserves the input record | 1.1.1.4.2 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.3 | Ub — freeze the branch row without reading the exterior raw table given the common Calls data and book inclusion | 1.1.1.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.3.1 | E — choose the retained input type | 1.1.1.4.3 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.3.2 | enabled — define the activation predicate | 1.1.1.4.3 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.3.3 | e — define the input record | 1.1.1.4.3 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.3.4 | zeros — define completed-zero witnesses | 1.1.1.4.3 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.3.5 | enabled_hi — agreement on Hi preserves activation | 1.1.1.4.3 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.3.6 | e_hi — agreement on Hi preserves the input record | 1.1.1.4.3 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.4 | Uo — freeze the owner row without reading the exterior raw table given the common Calls data and book inclusion | 1.1.1.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.4.1 | T — choose the owner input type | 1.1.1.4.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.4.2 | N — choose the neighbour record type | 1.1.1.4.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.4.3 | t — freeze owner inputs | 1.1.1.4.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.4.4 | nb — extract leaf-neighbour data | 1.1.1.4.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.4.5 | exitOne — specify the first finite return of one | 1.1.1.4.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.4.6 | t_hi — equality on upperHiLeaf preserves inputs | 1.1.1.4.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.4.4.7 | nb_F — leaf-fibre agreement preserves neighbours | 1.1.1.4.4 | 5 | astra-w23 | med | M | [Uniform2752ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) |
| 1.1.1.5 | ft — prove UpperFacts for each top replacement at level 3 given RecordedZeros and book inclusion | 1.1.1 | 5 | astra-w23 | high | L | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.5.1 | sp — split the row draw into independent parts | 1.1.1.5 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.5.2 | short — specify the insufficient-draw event | 1.1.1.5 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.5.3 | pairs — inject the offers on every nonshort prefix | 1.1.1.5 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.5.4 | carry — select a valid newCT index | 1.1.1.5 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.5.5 | loss — bound the short probability by the level allowance | 1.1.1.5 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.5.6 | issue — every nonshort nonexhausted replacement has the required upper witness | 1.1.1.5 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.5.7 | R2 — compare the old-width prefix and retained prefix only at actually shared indices | 1.1.1.5 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.5.7.1 | Bound addresses before the old cap | 1.1.1.5.7 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.5.7.2 | Route the overhang through the explicit exhaustion alternative | 1.1.1.5.7 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.5.8 | Supply the premises of recordedTop | 1.1.1.5 | 1 | astra-w23 | high | L | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.5.8.1 | Instantiate Calls for the installed capped traversal | 1.1.1.5.8 | 1 | astra-w23 | high | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.5.8.2 | Prove the zero-to-run implication for this row of RecordedZeros | 1.1.1.5.8 | 1 | astra-w23 | high | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.5.8.3 | Show Bank.book is a subset of the common domain | 1.1.1.5.8 | 3 | astra-w23 | high | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.6 | fs — prove UpperFacts for each suffix replacement at level 2 given RecordedZeros and book inclusion | 1.1.1 | 5 | astra-w23 | high | L | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.6.1 | sp — split the row draw into independent parts | 1.1.1.6 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.6.2 | short — specify the insufficient-draw event | 1.1.1.6 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.6.3 | pairs — inject the offers on every nonshort prefix | 1.1.1.6 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.6.4 | carry — select a valid newCT index | 1.1.1.6 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.6.5 | loss — bound the short probability by the level allowance | 1.1.1.6 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.6.6 | issue — every nonshort nonexhausted replacement has the required upper witness | 1.1.1.6 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.6.7 | R2 — compare the old-width prefix and retained prefix only at actually shared indices | 1.1.1.6 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.6.7.1 | Bound addresses before the old cap | 1.1.1.6.7 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.6.7.2 | Route the overhang through the explicit exhaustion alternative | 1.1.1.6.7 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.6.8 | Supply the premises of recordedSuffix | 1.1.1.6 | 1 | astra-w23 | high | L | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.6.8.1 | Instantiate Calls for the installed capped traversal | 1.1.1.6.8 | 1 | astra-w23 | high | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.6.8.2 | Prove the zero-to-run implication for this row of RecordedZeros | 1.1.1.6.8 | 1 | astra-w23 | high | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.6.8.3 | Show Bank.book is a subset of the common domain | 1.1.1.6.8 | 3 | astra-w23 | high | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.7 | fb — prove UpperFacts for each branch replacement at level 1 given RecordedZeros and book inclusion | 1.1.1 | 5 | astra-w23 | high | L | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.7.1 | sp — split the row draw into independent parts | 1.1.1.7 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.7.2 | short — specify the insufficient-draw event | 1.1.1.7 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.7.3 | pairs — inject the offers on every nonshort prefix | 1.1.1.7 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.7.4 | carry — select a valid newCT index | 1.1.1.7 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.7.5 | loss — bound the short probability by the level allowance | 1.1.1.7 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.7.6 | issue — every nonshort nonexhausted replacement has the required upper witness | 1.1.1.7 | 5 | astra-w23 | med | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.7.7 | R2 — compare the old-width prefix and retained prefix only at actually shared indices | 1.1.1.7 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.7.7.1 | Bound addresses before the old cap | 1.1.1.7.7 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.7.7.2 | Route the overhang through the explicit exhaustion alternative | 1.1.1.7.7 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.7.8 | Supply the premises of recordedBranch | 1.1.1.7 | 1 | astra-w23 | high | L | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 |
| 1.1.1.7.8.1 | Instantiate Calls for the installed capped traversal | 1.1.1.7.8 | 1 | astra-w23 | high | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.7.8.2 | Prove the zero-to-run implication for this row of RecordedZeros | 1.1.1.7.8 | 1 | astra-w23 | high | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.7.8.3 | Show Bank.book is a subset of the common domain | 1.1.1.7.8 | 3 | astra-w23 | high | M | bramcohen/astra-w17-reader-calls `a4561e219` R3uFacts2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.8 | fo — prove OwnerFacts for each owner replacement at level 0 given the ownerOfOrders inputs | 1.1.1 | 5 | astra-w23 | high | L | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 |
| 1.1.1.8.1 | sp — split the row draw into independent parts | 1.1.1.8 | 5 | astra-w23 | med | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 |
| 1.1.1.8.2 | short — specify the insufficient-draw event | 1.1.1.8 | 5 | astra-w23 | med | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 |
| 1.1.1.8.3 | pairs — inject the offers on every nonshort prefix | 1.1.1.8 | 5 | astra-w23 | med | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 |
| 1.1.1.8.4 | carry — select a valid newCT index | 1.1.1.8 | 5 | astra-w23 | med | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 |
| 1.1.1.8.5 | loss — bound the short probability by the level allowance | 1.1.1.8 | 5 | astra-w23 | med | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 |
| 1.1.1.8.6 | issue — every nonshort nonexhausted replacement yields the installed exitOne result | 1.1.1.8 | 5 | astra-w23 | med | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 |
| 1.1.1.8.7 | R2 — compare the old-width prefix and retained prefix only at actually shared indices | 1.1.1.8 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.8.7.1 | Bound addresses before the old cap | 1.1.1.8.7 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.8.7.2 | Route the overhang through the explicit exhaustion alternative | 1.1.1.8.7 | 3 | astra-w23 | med | M | [ReaderShortListsLog](ReaderShortListsLog2752.md) |
| 1.1.1.8.8 | Supply the premises of ownerOfOrders | 1.1.1.8 | 1 | astra-w23 | high | L | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 |
| 1.1.1.8.8.1 | Give the concrete draw split and carry index | 1.1.1.8.8 | 1 | astra-w23 | high | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.8.8.2 | Construct the root orders and overflow predicate | 1.1.1.8.8 | 1 | astra-w23 | high | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.8.8.3 | Bound the union of bad root and overflow by loss 0 | 1.1.1.8.8 | 1 | astra-w23 | high | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.8.8.4 | Supply exitOne on good nonoverflow orders when lost is false | 1.1.1.8.8 | 1 | astra-w23 | high | M | bramcohen/astra-w19-r3o `230eb322a` ReaderOwnerIssue2752 and [LeanRemaining](LeanRemaining2752.md) |
| 1.1.1.9 | rows — construct RowsPremise on the four installed predicates | 1.1.1 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.1 | B₀ — choose a common record space | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.2 | record — define the joint observation | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.3 | bt — decode the top predicate | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.4 | bs — decode the suffix predicate | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.5 | bb — decode the branch predicate | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.6 | bo — decode the owner predicate | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.7 | rec_top — prove top equivalence | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.8 | rec_suffix — prove suffix equivalence | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.9 | rec_branch — prove branch equivalence | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.10 | rec_owner — prove owner equivalence | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.11 | B — choose the coupling witness space | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.12 | keep — project the retained record | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.13 | joint — construct the probability law | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.14 | joint_fst — identify its first marginal with avgKeys nu (Experiment.original Dm) | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.9.15 | rec_keep — recover the record on support | 1.1.1.9 | 3 | astra-w23 | med | M | [ReaderAssembly](ReaderAssembly2752.md) |
| 1.1.1.10 | Factor the four constant row functions with fixedFactors given hb and normalized Calls | 1.1.1 | 4 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors · reviewed by astra-w21 |
| 1.1.1.10.1 | K — use Unit for the private key record | 1.1.1.10 | 6 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors |
| 1.1.1.10.2 | κ — map every secret to unit | 1.1.1.10 | 6 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors |
| 1.1.1.10.3 | rep — choose zero for the sole record | 1.1.1.10 | 6 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors |
| 1.1.1.10.4 | top — Ut₀ hb C ignores both external arguments | 1.1.1.10 | 6 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors |
| 1.1.1.10.5 | suffix — Us₀ hb C ignores both external arguments | 1.1.1.10 | 6 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors |
| 1.1.1.10.6 | branch — Ub₀ hb C ignores both external arguments | 1.1.1.10 | 6 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors |
| 1.1.1.10.7 | owner — Uo₀ hb C ignores both external arguments while retaining its input array | 1.1.1.10 | 6 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors |
| 1.1.1.10.8 | Bx — take FineRecord D Unit | 1.1.1.10 | 6 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors |
| 1.1.1.10.9 | recMap — use fineMap D with the constant key record | 1.1.1.10 | 6 | astra-w23 | med | M | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderRecord](../../src/Uniform2752ReaderRecord.lean) fixedFactors |
| 1.1.1.11 | R4 — use one tag law for failures, grid and physical reader | 1.1.1 | 3 | astra-w21 | high | L | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.11.1 | Z — choose a finite tag index | 1.1.1.11 | 3 | astra-w21 | med | M | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.11.2 | T — install the joint tag law | 1.1.1.11 | 3 | astra-w21 | med | M | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.11.3 | rep — represent avgKeys nu (Experiment.original Dm) | 1.1.1.11 | 3 | astra-w21 | med | M | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.11.4 | hu — live tags are usable | 1.1.1.11 | 3 | astra-w21 | med | M | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.11.5 | full — positive usable mass implies live | 1.1.1.11 | 3 | astra-w21 | med | M | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.11.6 | F — identify productFail on L2752 and the installed W2752 | 1.1.1.11 | 3 | astra-w21 | med | M | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.12 | panels — build a PhysicalTag on every live tag and instantiate slots | 1.1.1 | 1 | astra-w19 | med | M | [ReaderServiceRule](ReaderServiceRule2752.md) |
| 1.1.1.12.1 | v — choose a scan | 1.1.1.12 | 1 | astra-w19 | med | M | [ReaderServiceRule](ReaderServiceRule2752.md) |
| 1.1.1.12.2 | quiet — its other branch is pure false | 1.1.1.12 | 1 | astra-w19 | med | M | [ReaderServiceRule](ReaderServiceRule2752.md) |
| 1.1.1.12.3 | panel — instantiate the physical panel | 1.1.1.12 | 1 | astra-w19 | med | M | [ReaderServiceRule](ReaderServiceRule2752.md) |
| 1.1.1.12.4 | x — install coordinate labels | 1.1.1.12 | 1 | astra-w19 | med | M | [ReaderServiceRule](ReaderServiceRule2752.md) |
| 1.1.1.12.5 | cls — give the classifier | 1.1.1.12 | 1 | astra-w19 | med | M | [ReaderServiceRule](ReaderServiceRule2752.md) |
| 1.1.1.12.6 | coins — specify the coins | 1.1.1.12 | 1 | astra-w19 | med | M | [ReaderServiceRule](ReaderServiceRule2752.md) |
| 1.1.1.12.7 | pk — identify the public key | 1.1.1.12 | 1 | astra-w19 | med | M | [ReaderServiceRule](ReaderServiceRule2752.md) |
| 1.1.1.12.8 | Apply PhysicalTag.paid to the supplied panels for every active slot | 1.1.1.12 | 6 | astra-w19 | med | M | [Uniform2752ReaderLogAssembly](../../src/Uniform2752ReaderLogAssembly.lean) Log.physicalReader |
| 1.1.1.13 | bounds — construct GridBounds for every default b₀ via gridBounds_of_place_pop | 1.1.1 | 5 | astra-w23 | high | L | [ReaderPopulation2752](../../src/ReaderPopulation2752.lean) |
| 1.1.1.13.1 | Instantiate the shared population and grid parameters | 1.1.1.13 | 1 | astra-w21 | med | M | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.13.1.1 | Use B.space.Rows (Q−6) for Ω₀ | 1.1.1.13.1 | 5 | astra-w21 | med | S | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureRows2752 and [RowGate](RowGate2752.md) |
| 1.1.1.13.1.2 | Obtain Fintype by the finite sigma of reference fibres | 1.1.1.13.1 | 5 | astra-w21 | med | S | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureRows2752 and [RowGate](RowGate2752.md) |
| 1.1.1.13.1.3 | Apply Space.rows_nonempty to the reference rows | 1.1.1.13.1 | 5 | astra-w21 | med | S | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureRows2752 and [RowGate](RowGate2752.md) |
| 1.1.1.13.1.4 | Take active on the common exterior as Us | 1.1.1.13.1 | 5 | astra-w21 | med | S | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureCount2752 and [RowGate](RowGate2752.md) |
| 1.1.1.13.1.5 | X — take B.score a Q with B.lastTable on all rows | 1.1.1.13.1 | 5 | astra-w21 | med | S | bramcohen/astra-w22-nonce `0254befc1` SignLogInstalledGridDraw2752 |
| 1.1.1.13.1.6 | fee — fix the charge function | 1.1.1.13.1 | 1 | astra-w21 | med | S | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.13.1.7 | η — specify the signal event | 1.1.1.13.1 | 1 | astra-w21 | med | S | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.13.1.8 | pg — use machinePrograms SignerLog.sub | 1.1.1.13.1 | 5 | astra-w21 | med | S | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderLogAssembly](../../src/Uniform2752ReaderLogAssembly.lean) |
| 1.1.1.13.1.9 | z — use Log.slots at the given default and transport along equal active slots | 1.1.1.13.1 | 4 | astra-w21 | med | S | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderLogAssembly](../../src/Uniform2752ReaderLogAssembly.lean) · reviewed by astra-w21 |
| 1.1.1.13.1.10 | Use tags of the projected law with the same selector | 1.1.1.13.1 | 5 | astra-w21 | med | S | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureCount2752 and [RowGate](RowGate2752.md) |
| 1.1.1.13.1.11 | K₀ — take RawTable × Experiment.Seed D with classical decidable equality | 1.1.1.13.1 | 5 | astra-w21 | med | S | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderLogAssembly](../../src/Uniform2752ReaderLogAssembly.lean) |
| 1.1.1.13.1.12 | Z₀ — take the padded book leaf type before selector draws | 1.1.1.13.1 | 5 | astra-w21 | med | S | [FactoryRows](FactoryRows2752.md) and [Uniform2752ReaderLogAssembly](../../src/Uniform2752ReaderLogAssembly.lean) |
| 1.1.1.13.1.13 | V — choose the middle variable space | 1.1.1.13.1 | 1 | astra-w21 | med | S | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.13.2 | R8b — establish normalization and the source estimate on this population | 1.1.1.13 | 1 | astra-w21 | high | M | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.13.2.1 | Apply discarded to Factory.rows with the padded placement copies | 1.1.1.13.2 | 5 | astra-w21 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureLaw2752 |
| 1.1.1.13.2.2 | source — dominate the grid mean of fee plus signal by the weighted sum of restAt | 1.1.1.13.2 | 1 | astra-w21 | high | M | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.13.2.3 | Transport the source inequality to every idle default via grid_change_idle | 1.1.1.13.2 | 4 | astra-w23 | low | S | [FactoryRows](FactoryRows2752.md) · reviewed by astra-w21 |
| 1.1.1.13.3 | R7 — supply ReaderGateP on a common usable exterior for both key coordinates | 1.1.1.13 | 1 | astra-w23 | high | L | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) |
| 1.1.1.13.3.1 | Take m.delta on the underlying row | 1.1.1.13.3 | 4 | astra-w23 | high | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 and [RowGate](RowGate2752.md) · reviewed by astra-w21 |
| 1.1.1.13.3.2 | Use its exterior tape r.1.2 | 1.1.1.13.3 | 4 | astra-w23 | high | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 and [RowGate](RowGate2752.md) · reviewed by astra-w21 |
| 1.1.1.13.3.3 | Use m.tree r.1.1 | 1.1.1.13.3 | 4 | astra-w23 | high | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 and [RowGate](RowGate2752.md) · reviewed by astra-w21 |
| 1.1.1.13.3.4 | Use Desk.labels at every usable row | 1.1.1.13.3 | 4 | astra-w23 | high | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 and [RowGate](RowGate2752.md) · reviewed by astra-w21 |
| 1.1.1.13.3.5 | Use m.atCell on the underlying row with its own two coordinates | 1.1.1.13.3 | 5 | astra-w23 | high | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 and [RowGate](RowGate2752.md) |
| 1.1.1.13.3.5.1 | Δ — specify the deep reader | 1.1.1.13.3.5 | 5 | astra-w23 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.2 | allSites — prove siteOK at every pair of indices | 1.1.1.13.3.5 | 5 | astra-w23 | high | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.3 | Q — give ring query data | 1.1.1.13.3.5 | 5 | w12 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.4 | zavail — specify availability at every history | 1.1.1.13.3.5 | 5 | w12 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.5 | M — install middle candidate data | 1.1.1.13.3.5 | 5 | astra-w19 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.6 | hid — specify hidden labels | 1.1.1.13.3.5 | 5 | astra-w19 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.7 | vs — prove variable labels are the selected ones | 1.1.1.13.3.5 | 5 | astra-w19 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.8 | fi — fixed half sources lie in the selected exclusions | 1.1.1.13.3.5 | 5 | astra-w19 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.9 | vo — each value avoids its exclusions | 1.1.1.13.3.5 | 5 | astra-w19 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.10 | un — prove uniqueness for matching candidates | 1.1.1.13.3.5 | 5 | astra-w19 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.11 | R — install recorded cells | 1.1.1.13.3.5 | 5 | w12 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.12 | U — install the upper cells | 1.1.1.13.3.5 | 5 | astra-w23 | high | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.13 | pl — every physical chain packet has the live operand | 1.1.1.13.3.5 | 5 | astra-w23 | high | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.14 | bg — choose the common background | 1.1.1.13.3.5 | 5 | astra-w23 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.15 | T — give the actual answer map | 1.1.1.13.3.5 | 5 | astra-w23 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.17 | sk — install the key pair | 1.1.1.13.3.5 | 5 | astra-w23 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.18 | ho — the other-service function equals gateOther | 1.1.1.13.3.5 | 5 | astra-w23 | high | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.19 | hb — the deep background equals bg | 1.1.1.13.3.5 | 5 | astra-w23 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.20 | rs — every recorded cell satisfies Shape | 1.1.1.13.3.5 | 5 | w12 | med | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.21 | us — every upper cell satisfies Shape | 1.1.1.13.3.5 | 5 | astra-w23 | high | M | [ReaderPlace2752](../../src/ReaderPlace2752.lean) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.31 | place — combine the three installation facts after rewriting by replay_four | 1.1.1.13.3.5 | 5 | astra-w23 | low | S | bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 1.1.1.13.3.5.31.1 | Prescribed holds on the deep cells | 1.1.1.13.3.5.31 | 5 | astra-w23 | low | S | bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 Site.install |
| 1.1.1.13.3.5.31.2 | TableWord holds on the prescribed gate cells | 1.1.1.13.3.5.31 | 5 | astra-w23 | low | S | bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 Site.install |
| 1.1.1.13.3.5.31.3 | Outside both decoders and Gen the answer is the background word | 1.1.1.13.3.5.31 | 5 | astra-w23 | low | S | bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 Site.install |
| 1.1.1.13.3.6 | Apply cell_layer to the underlying row | 1.1.1.13.3 | 5 | astra-w23 | high | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 and [RowGate](RowGate2752.md) |
| 1.1.1.13.3.7 | Apply cell_key to the underlying row | 1.1.1.13.3 | 5 | astra-w23 | high | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 and [RowGate](RowGate2752.md) |
| 1.1.1.13.3.8 | Use f.direct.pad.common given a physical Factory and instantiate RowGate | 1.1.1.13.3 | 4 | astra-w23 | high | L | [FactoryRows](FactoryRows2752.md) and [RowGate](RowGate2752.md) · reviewed by astra-w21 |
| 1.1.1.13.3.8.1 | Use base D coin with fullTree at the given V | 1.1.1.13.3.8 | 5 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 direct, Direct2752 common, Padding2752 pad |
| 1.1.1.13.3.8.2 | Use spare on the sum of D and the pool of free cells | 1.1.1.13.3.8 | 5 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 direct, Direct2752 common, Padding2752 pad |
| 1.1.1.13.3.8.3 | Construct Snapshot.data from the service visits | 1.1.1.13.3.8 | 5 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 direct, Direct2752 common, Padding2752 pad |
| 1.1.1.13.3.8.3.1 | Supply active for each place given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.2 | Supply dummy value in V given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.3 | Supply rawQ quarter data given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.4 | Supply rawM middle data given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.5 | Supply rawR recurrence data given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.6 | Supply rawU upper family given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.7 | Supply domain of upper cells given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.8 | Supply releases on every history and location given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.9 | Supply hidden on every history and variable given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.10 | Supply available on every history and query given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.11 | Supply selected for middleData given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.12 | Supply fixedIn for middleData given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.13 | Supply different for middleData given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.14 | Supply unique for middleData given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.3.15 | Supply live for upperData given Visits | 1.1.1.13.3.8.3 | 5 | astra-w23 | high | M | bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Snapshot.data and [FactoryRows](FactoryRows2752.md) |
| 1.1.1.13.3.8.4 | Project sites from the service record | 1.1.1.13.3.8 | 5 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 direct, Direct2752 common, Padding2752 pad |
| 1.1.1.13.3.8.5 | Project options from the service record | 1.1.1.13.3.8 | 5 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 direct, Direct2752 common, Padding2752 pad |
| 1.1.1.13.3.8.6 | Project opening from the service record | 1.1.1.13.3.8 | 5 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 direct, Direct2752 common, Padding2752 pad |
| 1.1.1.13.3.8.7 | Use installed on the genuine column with the left projection of the padded array | 1.1.1.13.3.8 | 5 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 direct, Direct2752 common, Padding2752 pad |
| 1.1.1.13.3.8.8 | Project the raw tree from the service record | 1.1.1.13.3.8 | 5 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 direct, Direct2752 common, Padding2752 pad |
| 1.1.1.13.3.8.9 | Recover the weighted leaf law by reindexing each column and summing over the reference rows | 1.1.1.13.3.8 | 5 | astra-w23 | high | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureRows2752 row_sum and Space.mean |
| 1.1.1.13.3.8.10 | Supply the physical Factory and match the selected service on each snapshot | 1.1.1.13.3.8 | 1 | astra-w23 | high | L | [FactoryRows](FactoryRows2752.md) and 4.2–4.6 |
| 1.1.1.13.3.8.10.1 | Choose Policy.calls, retry and entry agreeing with the recorded rows of 1.1.1.5–8 | 1.1.1.13.3.8.10 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 ServiceRecord |
| 1.1.1.13.3.8.10.2 | Choose the extra footprint for the installed service | 1.1.1.13.3.8.10 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 ServiceRecord |
| 1.1.1.13.3.8.10.3 | Build Visits from the retained physical observations in 2 and 4.5 | 1.1.1.13.3.8.10 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 ServiceRecord |
| 1.1.1.13.3.8.10.3.1 | Choose the active predicate and keep domain at the saved snapshot | 1.1.1.13.3.8.10.3 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Visits |
| 1.1.1.13.3.8.10.3.2 | Construct Examined from the selected indices and exclusions of 2.2 | 1.1.1.13.3.8.10.3 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Visits |
| 1.1.1.13.3.8.10.3.3 | Identify quarter and recurrence data on the same snapshot | 1.1.1.13.3.8.10.3 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Visits |
| 1.1.1.13.3.8.10.3.4 | Supply fixed, reply and operand for the actual upper words | 1.1.1.13.3.8.10.3 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Visits |
| 1.1.1.13.3.8.10.3.5 | Identify releases, hidden and available even at unvisited histories | 1.1.1.13.3.8.10.3 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFamilies2752 Visits |
| 1.1.1.13.3.8.10.4 | Supply sites, options, opening and tree for the installed policy | 1.1.1.13.3.8.10 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 ServiceRecord |
| 1.1.1.13.3.8.10.5 | Match rebase and ordinary to the selected source table | 1.1.1.13.3.8.10 | 1 | astra-w23 | high | M | [FactoryRows](FactoryRows2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderMeasureFactory2752 ServiceRecord |
| 1.1.1.13.4 | R9a — supply the installed path and its payment interface | 1.1.1.13 | 1 | w12 | high | L | [ReaderR9Proof](ReaderR9Proof2752.md) |
| 1.1.1.13.4.1 | Keep — take Trial.Keep, equal to Draw.keep for the installed constructor | 1.1.1.13.4 | 4 | w12 | med | M | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.13.4.2 | I — take Trial.I on usable rows | 1.1.1.13.4 | 4 | w12 | med | M | [TrialScope](TrialScope2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderWriterLaunch2752 · reviewed by astra-w22 |
| 1.1.1.13.4.3 | L — identify linked failures | 1.1.1.13.4 | 1 | w12 | med | M | [ReaderR9Proof](ReaderR9Proof2752.md) |
| 1.1.1.13.4.4 | Active — require a kept successful issue at every sign presentation | 1.1.1.13.4 | 5 | w12 | med | M | [TrialScope](TrialScope2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderWriterLaunch2752 |
| 1.1.1.13.4.5 | Fits — use Trial.Fits with the clear event and preceding stars | 1.1.1.13.4 | 5 | w12 | med | M | [TrialScope](TrialScope2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderWriterLaunch2752 |
| 1.1.1.13.4.6 | x1 — use Draw.score_le everywhere | 1.1.1.13.4 | 5 | w12 | med | M | bramcohen/astra-w22-nonce `0254befc1` SignLogInstalledGridDraw2752 |
| 1.1.1.13.4.6.1 | Identify X with the trial success indicator even on the fallback table | 1.1.1.13.4.6 | 4 | astra-w23 | high | M | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.13.4.7 | hX — combine trial_keep_score with Draw.score_eq | 1.1.1.13.4 | 4 | w12 | med | M | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.13.4.8 | Exclude Diff at an agreed active signing visit given advance on the same draw | 1.1.1.13.4 | 4 | w12 | med | M | [SelectedWriter](SelectedWriter2752.md) · reviewed by astra-w22 |
| 1.1.1.13.4.8.1 | Convert grid agreement and Diff to the restricted trial at the simulated Run | 1.1.1.13.4.8 | 4 | astra-w23 | low | S | [TrialScope](TrialScope2752.md) · reviewed by astra-w22 |
| 1.1.1.13.4.8.2 | Apply activeWriter given InstalledAt and OutputRows at the active sign | 1.1.1.13.4.8 | 3 | astra-w23 | low | S | [ActiveWriter](ActiveWriter2752.md) |
| 1.1.1.13.4.8.3 | Derive PriorEvidence at the matched member given the two agreements and matched construction | 1.1.1.13.4.8 | 4 | astra-w23 | high | L | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |
| 1.1.1.13.4.8.3.1 | Supply Salts at the matched source via ShotTransfer on both compatible histories | 1.1.1.13.4.8.3 | 1 | astra-w23 | high | L | 5.6.1.4.5 and 5.7.1 |
| 1.1.1.13.4.8.3.2 | Supply BytesAgree at the matched source via HeadAgreement on both receipts | 1.1.1.13.4.8.3 | 1 | astra-w23 | high | L | 5.6.1.4.6 and 5.7.4 |
| 1.1.1.13.4.8.3.3 | Apply the transported runMatch and coefficient and scan equalities to the installed trial | 1.1.1.13.4.8.3 | 4 | astra-w23 | low | S | [MatchedPrior](MatchedPrior2752.md) and [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.13.4.8.4 | At an agreed step identify successor agreement with absence of trial Diff | 1.1.1.13.4.8 | 4 | astra-w23 | low | S | [SelectedWriter](SelectedWriter2752.md) · reviewed by astra-w22 |
| 1.1.1.13.4.8.5 | Apply scope_writer and successor agreement at the same index and full oracle | 1.1.1.13.4.8 | 4 | astra-w23 | low | S | [SelectedWriter](SelectedWriter2752.md) · reviewed by astra-w22 |
| 1.1.1.13.4.8.6 | Derive advance for the installed trial from PriorEvidence and coverage | 1.1.1.13.4.8 | 5 | astra-w23 | low | S | ReaderInstalledRunGrid2752 at `0254befc1` and 8.5 |
| 1.1.1.13.4.9 | fits — apply Trial.fits to the transported exclusions | 1.1.1.13.4 | 4 | w12 | med | M | [TrialScope](TrialScope2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderWriterLaunch2752 · reviewed by astra-w22 |
| 1.1.1.13.4.10 | hIL — use scope_launch and Trial.hIL on the original finite trial | 1.1.1.13.4 | 4 | w12 | med | M | [TrialScope](TrialScope2752.md) and bramcohen/astra-w22-nonce `0254befc1` ReaderWriterLaunch2752 · reviewed by astra-w22 |
| 1.1.1.13.4.10.1 | Produce the matching OnDraw on every usable row and column of the common population | 1.1.1.13.4.10 | 1 | astra-w23 | high | L | [TrialScope](TrialScope2752.md) and 5.3.2.5 |
| 1.1.1.13.5 | R9b — derive both release conclusions given the local joint supplier | 1.1.1.13 | 4 | astra-w22 | high | L | [ReleaseChoice](ReleaseChoice2752.md) · reviewed by astra-w22 |
| 1.1.1.13.5.1 | P — specialize to point2752 with height 197 and token 75723 | 1.1.1.13.5 | 4 | astra-w22 | med | M | [ReleaseChoice](ReleaseChoice2752.md) and [Uniform2752FinalPPoint2752](../../src/Uniform2752FinalPPoint2752.lean) · reviewed by astra-w22 |
| 1.1.1.13.5.2 | y — use zero with the empty list in descentK_reader | 1.1.1.13.5 | 4 | astra-w22 | med | M | [ReleaseChoice](ReleaseChoice2752.md) and [ReaderResidual2752](../../src/ReaderResidual2752.lean) · reviewed by astra-w22 |
| 1.1.1.13.5.3 | xsA — project the list from a single chosen pair at each usable triple | 1.1.1.13.5 | 4 | astra-w22 | med | M | [ReleaseChoice](ReleaseChoice2752.md) · reviewed by astra-w22 |
| 1.1.1.13.5.4 | yA — project the final digest from that same pair | 1.1.1.13.5 | 4 | astra-w22 | med | M | [ReleaseChoice](ReleaseChoice2752.md) · reviewed by astra-w22 |
| 1.1.1.13.5.5 | so — take StepsOff from release_pair with fixed list and answer | 1.1.1.13.5 | 5 | astra-w22 | med | M | bramcohen/astra-w22-nonce `0254befc1` ReaderVerifierRelease2752.release_pair |
| 1.1.1.13.5.6 | signal — take the event implication from the same release_pair | 1.1.1.13.5 | 5 | astra-w22 | med | M | bramcohen/astra-w22-nonce `0254befc1` ReaderVerifierRelease2752.release_pair |
| 1.1.1.13.5.7 | Supply Machine and Installed together on the full destination off failures and alarm before assuming event | 1.1.1.13.5 | 1 | astra-w23 | high | L | [ReleaseChoice](ReleaseChoice2752.md) and 5.8 |
| 1.1.1.13.5.8 | Choose the empty list and zero whenever the six supplier antecedents do not all hold | 1.1.1.13.5 | 4 | astra-w23 | low | S | [ReleaseChoice](ReleaseChoice2752.md) · reviewed by astra-w22 |
| 1.1.1.13.5.9 | Use the actual pair and contradict Fail with the fifth antecedent on the successful branch | 1.1.1.13.5 | 4 | astra-w23 | low | S | [ReleaseChoice](ReleaseChoice2752.md) · reviewed by astra-w22 |
| 1.1.1.13.6 | R9c — combine population launch, marker and linked estimates | 1.1.1.13 | 3 | astra-w22 | med | L | [ReaderR9Proof](ReaderR9Proof2752.md) |
| 1.1.1.13.6.1 | hI_pop — use ReaderAllowance.inputs with discarded and the aggregate inequalities of 5.1.2 | 1.1.1.13.6 | 5 | astra-w22 | med | M | [RowCharges](RowCharges2752.md) and Uniform2752NonceReaderInputs at `0254befc1` |
| 1.1.1.13.6.2 | hKb — apply ReaderAllowance.row at the chosen auxiliary count | 1.1.1.13.6 | 5 | astra-w22 | med | M | bramcohen/astra-w22-nonce `0254befc1` Uniform2752NonceAllowance and [RowCharges](RowCharges2752.md) |
| 1.1.1.13.6.3 | hL_pop — apply hL_pop_of_preExchange with the pre-exchange hypotheses of 5.9 | 1.1.1.13.6 | 6 | astra-w22 | med | M | [ReaderPopSuppliers2752](../../src/ReaderPopSuppliers2752.lean) and 5.9 |
| 1.1.1.13.7 | R10 — pay for the same gate data pointwise and on average | 1.1.1.13 | 1 | astra-w21 | high | L | [ReaderMeasureProof](ReaderMeasureProof2752.md) |
| 1.1.1.13.7.1 | D0 — extend the sum of HitDQ indicators by zero | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.2 | M — extend the sum of HitMid indicators by zero | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.3 | A — extend the sum of HitUp indicators by zero | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.4 | H0 — use liveH0 of the selected kinds on usable rows | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.5 | Z — use liveZ of the selected kinds on usable rows | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.6 | Hu — use liveHu of the selected kinds on usable rows | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.7 | Kc — use ReaderAllowance.count Us star M including the unusable correction | 1.1.1.13.7 | 5 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) and bramcohen/astra-w22-nonce `0254befc1` Uniform2752NonceAllowance |
| 1.1.1.13.7.8 | star — use liveStar of the selected kinds on usable rows | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.9 | Jx — extend the cast of J of suffix states by zero | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.10 | hD0 — HitDQ indicator ≤ D0 | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.11 | hM — HitMid indicator ≤ M | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.12 | hA — HitUp indicator ≤ A | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.13 | hJ — charge the number of states to Jx | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.14 | d0 — D0 nonnegative | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.15 | m0 — M nonnegative | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.16 | a0 — A nonnegative | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.17 | z0 — Z nonnegative | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.18 | j0 — Jx nonnegative | 1.1.1.13.7 | 4 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) · reviewed by astra-w22 |
| 1.1.1.13.7.19 | eD — total D0 ≤ total H0 under deep replacement and usability | 1.1.1.13.7 | 3 | astra-w21 | med | M | 4.4.3 and ReaderSuffixCharges2752 at bramcohen/astra-w21-measure `18c7ca6ad` |
| 1.1.1.13.7.20 | eM — total M ≤ readerGamma times total Z | 1.1.1.13.7 | 1 | astra-w21 | med | M | [RowCharges](RowCharges2752.md) and 4.4.4 |
| 1.1.1.13.7.21 | eA — total A ≤ total Hu under upper replacement and qualification | 1.1.1.13.7 | 3 | astra-w21 | med | M | 4.4.5 and ReaderSuffixCharges2752 at bramcohen/astra-w21-measure `18c7ca6ad` |
| 1.1.1.13.7.22 | budget — bound the five summands by fee on the same priced panel given simultaneous selectors | 1.1.1.13.7 | 3 | astra-w21 | med | M | 4.4.6 and ReaderSuffixCharges2752 at bramcohen/astra-w21-measure `18c7ca6ad` |
| 1.1.1.13.8 | path — combine the gate implications and finite population totals | 1.1.1.13 | 5 | astra-w23 | low | S | [ReaderPopulation2752](../../src/ReaderPopulation2752.lean) |
| 1.1.1.13.8.1 | Identify the states and service in installedPath2752_place_pop | 1.1.1.13.8 | 6 | astra-w23 | low | S | [ReaderPopulation2752](../../src/ReaderPopulation2752.lean) gridBounds_of_place_pop |
| 1.1.1.13.8.2 | Check the normalized path inequality is precisely GridBounds.path | 1.1.1.13.8 | 6 | astra-w23 | low | S | [ReaderPopulation2752](../../src/ReaderPopulation2752.lean) gridBounds_of_place_pop |
| 1.1.1.14 | Transfer logWin to the mean of B.score using the masked mean identity | 1.1.1 | 4 | astra-w23 | high | L | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.14.1 | Identify win with logWin by transportProgram at images2752 = SignerLog.sub | 1.1.1.14 | 6 | astra-w23 | med | M | [Uniform2752ReaderLogRecord](../../src/Uniform2752ReaderLogRecord.lean) |
| 1.1.1.14.2 | Apply retained_transfer with domain, sites, completeness and footprint coverage | 1.1.1.14 | 6 | astra-w23 | med | M | [Uniform2752ReaderLogAssembly](../../src/Uniform2752ReaderLogAssembly.lean) |
| 1.1.1.14.3 | Transfer the mean from B.before to B.lastTable with the same fallback | 1.1.1.14 | 4 | astra-w23 | med | M | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.14.3.1 | Identify the T field of atCell with Book.table at that leaf | 1.1.1.14.3 | 4 | astra-w23 | low | S | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.14.3.2 | Use physical_mean and Space.mean with the same fine-index reward | 1.1.1.14.3 | 4 | astra-w23 | low | S | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.14.3.3 | Write the usability mask in terms of the base component alone | 1.1.1.14.3 | 4 | astra-w23 | low | S | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.14.3.4 | Add the identical fallback contribution to both masked grid means | 1.1.1.14.3 | 4 | astra-w23 | low | S | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.14.3.5 | Identify the usable oracle with physical on the underlying row | 1.1.1.14.3 | 4 | astra-w23 | low | S | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.14.3.6 | Realize the private coin as a function of the base index on the installed draw | 1.1.1.14.3 | 1 | astra-w23 | high | M | [RowExchange](RowExchange2752.md) and 4.2 |
| 1.1.1.14.4 | Use Preparation.transfer once on the before score with the identity permutation | 1.1.1.14 | 4 | astra-w23 | med | M | [RowExchange](RowExchange2752.md) · reviewed by astra-w21 |
| 1.1.1.14.4.1 | Obtain the before-table mixture pm for every column and every rational reward on tables and coins | 1.1.1.14.4 | 1 | astra-w23 | high | L | bramcohen/astra-w22-nonce `0254befc1` SignLogInstalledGridDraw2752 Draw.prepare and 5.3 |
| 1.1.1.14.4.2 | Verify the same reference rows support the physical service and the selected source panel | 1.1.1.14.4 | 1 | astra-w23 | high | L | ReaderSourceRows2752 at `cb53a0247` and 4.4.7 |
| 1.1.1.14.5 | On the expanded Pool route retain the realized fallback and use Draw.physical_transfer | 1.1.1.14 | 4 | astra-w23 | high | M | [PoolTransport](PoolTransport2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.1 | Match old eligibility to the fresh live predicate by one permutation preserving both tickets | 1.1.1.14.5 | 3 | astra-w23 | med | M | ReaderPoolLaw2752 §§3–4 at `cb53a0247` |
| 1.1.1.14.5.2 | Embed old live members into the whole row type by restricting that permutation | 1.1.1.14.5 | 4 | astra-w23 | med | M | [PoolTransport](PoolTransport2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.3 | Apply the unfiltered sample count with normalized headers, seed, salt, coins and ordinary words jointly | 1.1.1.14.5 | 4 | astra-w23 | med | M | 5.1.2.6.1 and NonceColumnAudit2752 §2 at `e10bcd73c` |
| 1.1.1.14.5.4 | Pull all template projections back to the same matched member | 1.1.1.14.5 | 4 | astra-w23 | med | M | [PoolTransport](PoolTransport2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.5 | Identify the overlay on this member with the unfiltered sample using the same auxiliary words | 1.1.1.14.5 | 1 | astra-w23 | high | M | 4.6 and 5.1.2.6.2 |
| 1.1.1.14.5.6 | Inject the live fibre into the full sample fibre after cylinder_count with Unit | 1.1.1.14.5 | 4 | astra-w23 | med | M | [PoolTransport](PoolTransport2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.7 | Pass from prescribed to room at Q−6 | 1.1.1.14.5 | 5 | astra-w23 | med | M | bramcohen/astra-w22-nonce `0254befc1` SignLogInstalledGridCapacity2752 |
| 1.1.1.14.5.8 | Use Template.realize and keep the actual back for both the score and trial | 1.1.1.14.5 | 5 | astra-w23 | med | M | bramcohen/astra-w22-nonce `0254befc1` SignLogInstalledGridCarrier2752 |
| 1.1.1.14.5.9 | Apply Template.fibres on the same expanded draw | 1.1.1.14.5 | 5 | astra-w23 | med | M | bramcohen/astra-w22-nonce `0254befc1` SignLogInstalledGridCarrier2752 |
| 1.1.1.14.5.10 | Use carrier_count with the original ready predicate | 1.1.1.14.5 | 5 | astra-w23 | med | M | bramcohen/astra-w22-nonce `0254befc1` SignLogInstalledGridCarrier2752 |
| 1.1.1.14.5.11 | Supply one matched ordinary table to every reader of the transported member | 1.1.1.14.5 | 4 | astra-w23 | high | M | [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.11.1 | Recover the matched ordinary background via agreeWith | 1.1.1.14.5.11 | 4 | astra-w23 | med | M | [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.11.2 | Apply installed_seed after replacing the ordinary hash parameter | 1.1.1.14.5.11 | 4 | astra-w23 | med | M | [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.11.3 | Use Attached.full with the new template and its dependent spare index | 1.1.1.14.5.11 | 4 | astra-w23 | med | M | [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.11.4 | Identify raw, private tape, ordinary table and decoded datum jointly | 1.1.1.14.5.11 | 4 | astra-w23 | med | M | [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.11.5 | Build memberScan and keptScan from the same raw and ordinary projections | 1.1.1.14.5.11 | 4 | astra-w23 | med | M | [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.11.6 | Use the same ordinary input for ordinaryZeros, vector, grantInput and MenuSource.build | 1.1.1.14.5.11 | 4 | astra-w23 | med | M | [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.11.7 | Compute rootCells, packetKey, atHash and the attached record at one hash | 1.1.1.14.5.11 | 4 | astra-w23 | med | M | [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.11.8 | Apply message_eq, rootRead and saltFull to transport the particular installed fields | 1.1.1.14.5.11 | 4 | astra-w23 | med | M | [TransportedMember](TransportedMember2752.md) · reviewed by astra-w22 |
| 1.1.1.14.5.11.9 | Realize the complete decoded signed record at the matched member with consistent selector and service | 1.1.1.14.5.11 | 1 | astra-w23 | high | M | [TransportedMember](TransportedMember2752.md) and 4.6 |
| 1.1.2 | Close Reader2752 fields after preparedReader and the image transport | 1.1 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.1 | Msg — fix the message type | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.2 | C — fix the coin type | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.3 | fMsg — supply Fintype Msg | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.4 | dMsg — supply DecidableEq Msg | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.5 | fC — supply Fintype C | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.6 | coin — instantiate the conditional coin law | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.7 | v — instantiate the scan input | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.8 | adv — instantiate the digest adversary | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.9 | amount — identify the nonnegative charge | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.10 | cmp — obtain Comparison at point2752 | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.1.2.11 | top — bound win by the scaled expected amount | 1.1.2 | 5 | astra-w23 | low | S | [Uniform2752SecurityImages2752](../../src/Uniform2752SecurityImages2752.lean) |
| 1.2 | hM1 — 10⁶ (5713/4002) tableCost repairRate ≤ 10375 | 1 | 5 | astra-w23 | med | L | [SecurityBands2752](../../src/SecurityBands2752.lean) |
| 1.3 | hH1 — 10⁶ largeBill coreHeavy ≤ 71358/100 | 1 | 5 | astra-w23 | med | L | [Uniform2752LargeRetained](../../src/Uniform2752LargeRetained.lean) |
| 1.4 | hkg — KeygenFloor.hkg gives 380724 ≤ calls for every h and sk | 1 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.4.1 | KeygenFloor.keygen_prefix accounts for the calls in the key generation prefix | 1.4 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.4.1.1 | KeygenFloor.treeSeg accounts for the calls in the tree traversal from the prologue | 1.4.1 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.4.1.1.1 | KeygenFloor.partSeg accounts for the calls in the tree part for group g | 1.4.1.1 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.4.1.1.1.1 | KeygenFloor.groupSeg accounts for the calls in the single group starting at coefficient entry | 1.4.1.1.1 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.4.1.1.1.1.1 | KeygenFloor.leavesSeg accounts for the calls in the remaining leaf sequence | 1.4.1.1.1.1 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.4.1.1.1.1.1.1 | KeygenFloor.leafSeg accounts for the calls in the one leaf from entry | 1.4.1.1.1.1.1 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.4.1.1.1.1.1.1.1 | KeygenFloor.allChainsSeg accounts for the calls in the sequence of bounded chains | 1.4.1.1.1.1.1.1 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.4.1.1.1.1.1.1.1.1 | KeygenFloor.chainOne accounts for the calls in the one positive chain | 1.4.1.1.1.1.1.1.1 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.4.1.1.1.1.1.1.1.1.1 | KeygenFloor.chainSeg accounts for the calls in the chain segment | 1.4.1.1.1.1.1.1.1.1 | 6 | astra-w23 | low | S | [Uniform2752KeygenPrefix](../../src/Uniform2752KeygenPrefix.lean) |
| 1.5 | Identify the exact image used by every physical witness with the security target | 1 | 1 | astra-w23 | med | M | [LeanRemaining](LeanRemaining2752.md) |
| 1.6 | X0 — specialize Narrow.security_images2752_rankStep on the same images | 1 | 5 | astra-w23 | low | S | [LeanRemaining](LeanRemaining2752.md) |
| 1.6.1 | RankStepHoldsNarrow instantiated by RankSlicesAll | 1.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.1 | RankCert.sliceK_0_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.2 | RankCert.sliceK_1_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.3 | RankCert.sliceK_1_1 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.4 | RankCert.sliceK_1_2 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.5 | RankCert.sliceK_1_3 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.6 | RankCert.sliceK_1_4 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.7 | RankCert.sliceK_2_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.8 | RankCert.sliceK_2_1 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.9 | RankCert.sliceK_2_2 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.10 | RankCert.sliceK_2_3 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.11 | RankCert.sliceK_2_4 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.12 | RankCert.sliceK_4_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.13 | RankCert.sliceK_4_1 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.14 | RankCert.sliceK_4_2 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.15 | RankCert.sliceK_4_3 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.16 | RankCert.sliceK_4_4 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.17 | RankCert.sliceK_5_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.18 | RankCert.sliceK_5_1 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.19 | RankCert.sliceK_5_2 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.20 | RankCert.sliceK_5_3 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.1.21 | RankCert.sliceK_5_4 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) |
| 1.6.2 | RootCostV5N supplies the chosen root comparisons | 1.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV5N](../../src/Uniform2752FinalPProductRootCostV5N.lean) |
| 1.6.2.1 | Product rootCostV_6_16 under the shared narrow rank instance for load 6, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV4N](../../src/Uniform2752FinalPProductRootCostV4N.lean) |
| 1.6.2.1.1 | quota6_16_ok certifies the Product quota for load 6, width 16 | 1.6.2.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV4N](../../src/Uniform2752FinalPProductRootCostV4N.lean) |
| 1.6.2.1.2 | Use G6_16_supported on supported states to specialize the bank guard comparison of 1.6.7 for load 6, width 16 | 1.6.2.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV4N](../../src/Uniform2752FinalPProductRootCostV4N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.1.3 | Oe6_16_pay_eq identifies the exact payment | 1.6.2.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV4N](../../src/Uniform2752FinalPProductRootCostV4N.lean) |
| 1.6.2.1.4 | Oe6_16_items_eq identifies the supported items | 1.6.2.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV4N](../../src/Uniform2752FinalPProductRootCostV4N.lean) |
| 1.6.2.2 | Product rootCostV_7_16 under the shared narrow rank instance for load 7, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.2.1 | quota7_16_ok certifies the Product quota for load 7, width 16 | 1.6.2.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.2.2 | Use G7_16_bankG to specialize the bank guard comparison of 1.6.7 for load 7, width 16 | 1.6.2.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.3 | Product rootCostV_8_16 under the shared narrow rank instance for load 8, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.3.1 | quota8_16_ok certifies the Product quota for load 8, width 16 | 1.6.2.3 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.3.2 | Use G8_16_bankG to specialize the bank guard comparison of 1.6.7 for load 8, width 16 | 1.6.2.3 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.4 | Product rootCostV_9_16 under the shared narrow rank instance for load 9, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.4.1 | quota9_16_ok certifies the Product quota for load 9, width 16 | 1.6.2.4 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.4.2 | Use G9_16_bankG to specialize the bank guard comparison of 1.6.7 for load 9, width 16 | 1.6.2.4 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.5 | Product rootCostV_10_16 under the shared narrow rank instance for load 10, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.5.1 | quota10_16_ok certifies the Product quota for load 10, width 16 | 1.6.2.5 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.5.2 | Use G10_16_bankG to specialize the bank guard comparison of 1.6.7 for load 10, width 16 | 1.6.2.5 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.6 | Product rootCostV_11_16 under the shared narrow rank instance for load 11, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.6.1 | quota11_16_ok certifies the Product quota for load 11, width 16 | 1.6.2.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.6.2 | Use G11_16_bankG to specialize the bank guard comparison of 1.6.7 for load 11, width 16 | 1.6.2.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.7 | Product rootCostV_12_16 under the shared narrow rank instance for load 12, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.7.1 | quota12_16_ok certifies the Product quota for load 12, width 16 | 1.6.2.7 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.7.2 | Use G12_16_bankG to specialize the bank guard comparison of 1.6.7 for load 12, width 16 | 1.6.2.7 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.8 | Product rootCostV_13_16 under the shared narrow rank instance for load 13, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.8.1 | quota13_16_ok certifies the Product quota for load 13, width 16 | 1.6.2.8 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.8.2 | Use G13_16_bankG to specialize the bank guard comparison of 1.6.7 for load 13, width 16 | 1.6.2.8 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.9 | Product rootCostV_14_16 under the shared narrow rank instance for load 14, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.9.1 | quota14_16_ok certifies the Product quota for load 14, width 16 | 1.6.2.9 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.9.2 | Use G14_16_bankG to specialize the bank guard comparison of 1.6.7 for load 14, width 16 | 1.6.2.9 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.10 | Product rootCostV_15_16 under the shared narrow rank instance for load 15, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.10.1 | quota15_16_ok certifies the Product quota for load 15, width 16 | 1.6.2.10 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.10.2 | Use G15_16_bankG to specialize the bank guard comparison of 1.6.7 for load 15, width 16 | 1.6.2.10 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.11 | Product rootCostV_16_16 under the shared narrow rank instance for load 16, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.11.1 | quota16_16_ok certifies the Product quota for load 16, width 16 | 1.6.2.11 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.11.2 | Use G16_16_bankG to specialize the bank guard comparison of 1.6.7 for load 16, width 16 | 1.6.2.11 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.12 | Product rootCostV_17_16 under the shared narrow rank instance for load 17, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.12.1 | quota17_16_ok certifies the Product quota for load 17, width 16 | 1.6.2.12 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.12.2 | Use G17_16_bankG to specialize the bank guard comparison of 1.6.7 for load 17, width 16 | 1.6.2.12 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.13 | Product rootCostV_18_16 under the shared narrow rank instance for load 18, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.13.1 | quota18_16_ok certifies the Product quota for load 18, width 16 | 1.6.2.13 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.13.2 | Use G18_16_bankG to specialize the bank guard comparison of 1.6.7 for load 18, width 16 | 1.6.2.13 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.14 | Product rootCostV_19_16 under the shared narrow rank instance for load 19, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.14.1 | quota19_16_ok certifies the Product quota for load 19, width 16 | 1.6.2.14 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.14.2 | Use G19_16_bankG to specialize the bank guard comparison of 1.6.7 for load 19, width 16 | 1.6.2.14 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.15 | Product rootCostV_20_16 under the shared narrow rank instance for load 20, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.15.1 | quota20_16_ok certifies the Product quota for load 20, width 16 | 1.6.2.15 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.15.2 | Use G20_16_bankG to specialize the bank guard comparison of 1.6.7 for load 20, width 16 | 1.6.2.15 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.16 | Product rootCostV_21_16 under the shared narrow rank instance for load 21, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.16.1 | quota21_16_ok certifies the Product quota for load 21, width 16 | 1.6.2.16 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.16.2 | Use G21_16_bankG to specialize the bank guard comparison of 1.6.7 for load 21, width 16 | 1.6.2.16 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.17 | Product rootCostV_22_16 under the shared narrow rank instance for load 22, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.17.1 | quota22_16_ok certifies the Product quota for load 22, width 16 | 1.6.2.17 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.17.2 | Use G22_16_bankG to specialize the bank guard comparison of 1.6.7 for load 22, width 16 | 1.6.2.17 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.18 | Product rootCostV_23_16 under the shared narrow rank instance for load 23, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.18.1 | quota23_16_ok certifies the Product quota for load 23, width 16 | 1.6.2.18 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.18.2 | Use G23_16_bankG to specialize the bank guard comparison of 1.6.7 for load 23, width 16 | 1.6.2.18 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.19 | Product rootCostV_24_16 under the shared narrow rank instance for load 24, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.19.1 | quota24_16_ok certifies the Product quota for load 24, width 16 | 1.6.2.19 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.19.2 | Use G24_16_bankG to specialize the bank guard comparison of 1.6.7 for load 24, width 16 | 1.6.2.19 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.20 | Product rootCostV_25_16 under the shared narrow rank instance for load 25, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.20.1 | quota25_16_ok certifies the Product quota for load 25, width 16 | 1.6.2.20 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.20.2 | Use G25_16_bankG to specialize the bank guard comparison of 1.6.7 for load 25, width 16 | 1.6.2.20 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.21 | Product rootCostV_26_16 under the shared narrow rank instance for load 26, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.21.1 | quota26_16_ok certifies the Product quota for load 26, width 16 | 1.6.2.21 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.21.2 | Use G26_16_bankG to specialize the bank guard comparison of 1.6.7 for load 26, width 16 | 1.6.2.21 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.22 | Product rootCostV_27_16 under the shared narrow rank instance for load 27, width 16 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.22.1 | quota27_16_ok certifies the Product quota for load 27, width 16 | 1.6.2.22 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) |
| 1.6.2.22.2 | Use G27_16_bankG to specialize the bank guard comparison of 1.6.7 for load 27, width 16 | 1.6.2.22 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV2N](../../src/Uniform2752FinalPProductRootCostV2N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.23 | Product rootCostV_9_32 under the shared narrow rank instance for load 9, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.23.1 | quota9_32_ok certifies the Product quota for load 9, width 32 | 1.6.2.23 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.23.2 | Use G9_32_bankG to specialize the bank guard comparison of 1.6.7 for load 9, width 32 | 1.6.2.23 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.24 | Product rootCostV_10_32 under the shared narrow rank instance for load 10, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.24.1 | quota10_32_ok certifies the Product quota for load 10, width 32 | 1.6.2.24 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.24.2 | Use G10_32_bankG to specialize the bank guard comparison of 1.6.7 for load 10, width 32 | 1.6.2.24 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.25 | Product rootCostV_11_32 under the shared narrow rank instance for load 11, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.25.1 | quota11_32_ok certifies the Product quota for load 11, width 32 | 1.6.2.25 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.25.2 | Use G11_32_bankG to specialize the bank guard comparison of 1.6.7 for load 11, width 32 | 1.6.2.25 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.26 | Product rootCostV_12_32 under the shared narrow rank instance for load 12, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.26.1 | quota12_32_ok certifies the Product quota for load 12, width 32 | 1.6.2.26 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.26.2 | Use G12_32_bankG to specialize the bank guard comparison of 1.6.7 for load 12, width 32 | 1.6.2.26 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.27 | Product rootCostV_13_32 under the shared narrow rank instance for load 13, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.27.1 | quota13_32_ok certifies the Product quota for load 13, width 32 | 1.6.2.27 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.27.2 | Use G13_32_bankG to specialize the bank guard comparison of 1.6.7 for load 13, width 32 | 1.6.2.27 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.28 | Product rootCostV_14_32 under the shared narrow rank instance for load 14, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.28.1 | quota14_32_ok certifies the Product quota for load 14, width 32 | 1.6.2.28 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.28.2 | Use G14_32_bankG to specialize the bank guard comparison of 1.6.7 for load 14, width 32 | 1.6.2.28 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.29 | Product rootCostV_15_32 under the shared narrow rank instance for load 15, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.29.1 | quota15_32_ok certifies the Product quota for load 15, width 32 | 1.6.2.29 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.29.2 | Use G15_32_bankG to specialize the bank guard comparison of 1.6.7 for load 15, width 32 | 1.6.2.29 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.30 | Product rootCostV_16_32 under the shared narrow rank instance for load 16, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.30.1 | quota16_32_ok certifies the Product quota for load 16, width 32 | 1.6.2.30 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.30.2 | Use G16_32_bankG to specialize the bank guard comparison of 1.6.7 for load 16, width 32 | 1.6.2.30 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.31 | Product rootCostV_17_32 under the shared narrow rank instance for load 17, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.31.1 | quota17_32_ok certifies the Product quota for load 17, width 32 | 1.6.2.31 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.31.2 | Use G17_32_bankG to specialize the bank guard comparison of 1.6.7 for load 17, width 32 | 1.6.2.31 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.32 | Product rootCostV_18_32 under the shared narrow rank instance for load 18, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.32.1 | quota18_32_ok certifies the Product quota for load 18, width 32 | 1.6.2.32 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.32.2 | Use G18_32_bankG to specialize the bank guard comparison of 1.6.7 for load 18, width 32 | 1.6.2.32 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.33 | Product rootCostV_19_32 under the shared narrow rank instance for load 19, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.33.1 | quota19_32_ok certifies the Product quota for load 19, width 32 | 1.6.2.33 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.33.2 | Use G19_32_bankG to specialize the bank guard comparison of 1.6.7 for load 19, width 32 | 1.6.2.33 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.34 | Product rootCostV_20_32 under the shared narrow rank instance for load 20, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.34.1 | quota20_32_ok certifies the Product quota for load 20, width 32 | 1.6.2.34 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.34.2 | Use G20_32_bankG to specialize the bank guard comparison of 1.6.7 for load 20, width 32 | 1.6.2.34 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.35 | Product rootCostV_21_32 under the shared narrow rank instance for load 21, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.35.1 | quota21_32_ok certifies the Product quota for load 21, width 32 | 1.6.2.35 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.35.2 | Use G21_32_bankG to specialize the bank guard comparison of 1.6.7 for load 21, width 32 | 1.6.2.35 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.36 | Product rootCostV_22_32 under the shared narrow rank instance for load 22, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.36.1 | quota22_32_ok certifies the Product quota for load 22, width 32 | 1.6.2.36 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.36.2 | Use G22_32_bankG to specialize the bank guard comparison of 1.6.7 for load 22, width 32 | 1.6.2.36 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.37 | Product rootCostV_23_32 under the shared narrow rank instance for load 23, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.37.1 | quota23_32_ok certifies the Product quota for load 23, width 32 | 1.6.2.37 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.37.2 | Use G23_32_bankG to specialize the bank guard comparison of 1.6.7 for load 23, width 32 | 1.6.2.37 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.38 | Product rootCostV_24_32 under the shared narrow rank instance for load 24, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.38.1 | quota24_32_ok certifies the Product quota for load 24, width 32 | 1.6.2.38 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.38.2 | Use G24_32_bankG to specialize the bank guard comparison of 1.6.7 for load 24, width 32 | 1.6.2.38 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.39 | Product rootCostV_25_32 under the shared narrow rank instance for load 25, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.39.1 | quota25_32_ok certifies the Product quota for load 25, width 32 | 1.6.2.39 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.39.2 | Use G25_32_bankG to specialize the bank guard comparison of 1.6.7 for load 25, width 32 | 1.6.2.39 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.2.40 | Product rootCostV_26_32 under the shared narrow rank instance for load 26, width 32 | 1.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.40.1 | quota26_32_ok certifies the Product quota for load 26, width 32 | 1.6.2.40 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) |
| 1.6.2.40.2 | Use G26_32_bankG to specialize the bank guard comparison of 1.6.7 for load 26, width 32 | 1.6.2.40 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductRootCostV3N](../../src/Uniform2752FinalPProductRootCostV3N.lean) and [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.3 | Discharge the 99 column targets via ColumnsTBoundsCells | 1.6 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.1 | readout_0_8 supplies tgt33 at load 9, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.1.1 | Bound meanRoot by its column target at load 9, width 16 for CellDataV.tbounds | 1.6.3.1 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.1.2 | Bound weighted Phi at 2 by its column target at load 9, width 16 for CellDataV.tbounds | 1.6.3.1 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.1.3 | Bound feeRoot by its column target at load 9, width 16 for CellDataV.tbounds | 1.6.3.1 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.2 | readout_0_9 supplies tgt33 at load 10, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.2.1 | Bound meanRoot by its column target at load 10, width 16 for CellDataV.tbounds | 1.6.3.2 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.2.2 | Bound weighted Phi at 2 by its column target at load 10, width 16 for CellDataV.tbounds | 1.6.3.2 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.2.3 | Bound feeRoot by its column target at load 10, width 16 for CellDataV.tbounds | 1.6.3.2 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.3 | readout_0_10 supplies tgt33 at load 11, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.3.1 | Bound meanRoot by its column target at load 11, width 16 for CellDataV.tbounds | 1.6.3.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.3.2 | Bound weighted Phi at 2 by its column target at load 11, width 16 for CellDataV.tbounds | 1.6.3.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.3.3 | Bound feeRoot by its column target at load 11, width 16 for CellDataV.tbounds | 1.6.3.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.4 | readout_0_11 supplies tgt33 at load 12, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.4.1 | Bound meanRoot by its column target at load 12, width 16 for CellDataV.tbounds | 1.6.3.4 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.4.2 | Bound weighted Phi at 2 by its column target at load 12, width 16 for CellDataV.tbounds | 1.6.3.4 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.4.3 | Bound feeRoot by its column target at load 12, width 16 for CellDataV.tbounds | 1.6.3.4 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.5 | readout_0_12 supplies tgt33 at load 13, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.5.1 | Bound meanRoot by its column target at load 13, width 16 for CellDataV.tbounds | 1.6.3.5 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.5.2 | Bound weighted Phi at 2 by its column target at load 13, width 16 for CellDataV.tbounds | 1.6.3.5 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.5.3 | Bound feeRoot by its column target at load 13, width 16 for CellDataV.tbounds | 1.6.3.5 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.6 | readout_0_13 supplies tgt33 at load 14, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.6.1 | Bound meanRoot by its column target at load 14, width 16 for CellDataV.tbounds | 1.6.3.6 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.6.2 | Bound weighted Phi at 2 by its column target at load 14, width 16 for CellDataV.tbounds | 1.6.3.6 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.6.3 | Bound feeRoot by its column target at load 14, width 16 for CellDataV.tbounds | 1.6.3.6 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.7 | readout_0_14 supplies tgt33 at load 15, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.7.1 | Bound meanRoot by its column target at load 15, width 16 for CellDataV.tbounds | 1.6.3.7 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.7.2 | Bound weighted Phi at 2 by its column target at load 15, width 16 for CellDataV.tbounds | 1.6.3.7 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.7.3 | Bound feeRoot by its column target at load 15, width 16 for CellDataV.tbounds | 1.6.3.7 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.8 | readout_0_15 supplies tgt33 at load 16, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.8.1 | Bound meanRoot by its column target at load 16, width 16 for CellDataV.tbounds | 1.6.3.8 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.8.2 | Bound weighted Phi at 2 by its column target at load 16, width 16 for CellDataV.tbounds | 1.6.3.8 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.8.3 | Bound feeRoot by its column target at load 16, width 16 for CellDataV.tbounds | 1.6.3.8 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.9 | readout_0_16 supplies tgt33 at load 17, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.9.1 | Bound meanRoot by its column target at load 17, width 16 for CellDataV.tbounds | 1.6.3.9 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.9.2 | Bound weighted Phi at 2 by its column target at load 17, width 16 for CellDataV.tbounds | 1.6.3.9 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.9.3 | Bound feeRoot by its column target at load 17, width 16 for CellDataV.tbounds | 1.6.3.9 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.10 | readout_0_17 supplies tgt33 at load 18, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.10.1 | Bound meanRoot by its column target at load 18, width 16 for CellDataV.tbounds | 1.6.3.10 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.10.2 | Bound weighted Phi at 2 by its column target at load 18, width 16 for CellDataV.tbounds | 1.6.3.10 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.10.3 | Bound feeRoot by its column target at load 18, width 16 for CellDataV.tbounds | 1.6.3.10 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.11 | readout_0_18 supplies tgt33 at load 19, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.11.1 | Bound meanRoot by its column target at load 19, width 16 for CellDataV.tbounds | 1.6.3.11 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.11.2 | Bound weighted Phi at 2 by its column target at load 19, width 16 for CellDataV.tbounds | 1.6.3.11 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.11.3 | Bound feeRoot by its column target at load 19, width 16 for CellDataV.tbounds | 1.6.3.11 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.12 | readout_0_19 supplies tgt33 at load 20, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.12.1 | Bound meanRoot by its column target at load 20, width 16 for CellDataV.tbounds | 1.6.3.12 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.12.2 | Bound weighted Phi at 2 by its column target at load 20, width 16 for CellDataV.tbounds | 1.6.3.12 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.12.3 | Bound feeRoot by its column target at load 20, width 16 for CellDataV.tbounds | 1.6.3.12 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.13 | readout_0_20 supplies tgt33 at load 21, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.13.1 | Bound meanRoot by its column target at load 21, width 16 for CellDataV.tbounds | 1.6.3.13 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.13.2 | Bound weighted Phi at 2 by its column target at load 21, width 16 for CellDataV.tbounds | 1.6.3.13 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.13.3 | Bound feeRoot by its column target at load 21, width 16 for CellDataV.tbounds | 1.6.3.13 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.14 | readout_0_21 supplies tgt33 at load 22, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.14.1 | Bound meanRoot by its column target at load 22, width 16 for CellDataV.tbounds | 1.6.3.14 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.14.2 | Bound weighted Phi at 2 by its column target at load 22, width 16 for CellDataV.tbounds | 1.6.3.14 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.14.3 | Bound feeRoot by its column target at load 22, width 16 for CellDataV.tbounds | 1.6.3.14 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.15 | readout_0_22 supplies tgt33 at load 23, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.15.1 | Bound meanRoot by its column target at load 23, width 16 for CellDataV.tbounds | 1.6.3.15 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.15.2 | Bound weighted Phi at 2 by its column target at load 23, width 16 for CellDataV.tbounds | 1.6.3.15 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.15.3 | Bound feeRoot by its column target at load 23, width 16 for CellDataV.tbounds | 1.6.3.15 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.16 | readout_0_23 supplies tgt33 at load 24, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.16.1 | Bound meanRoot by its column target at load 24, width 16 for CellDataV.tbounds | 1.6.3.16 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.16.2 | Bound weighted Phi at 2 by its column target at load 24, width 16 for CellDataV.tbounds | 1.6.3.16 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.16.3 | Bound feeRoot by its column target at load 24, width 16 for CellDataV.tbounds | 1.6.3.16 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.17 | readout_0_24 supplies tgt33 at load 25, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.17.1 | Bound meanRoot by its column target at load 25, width 16 for CellDataV.tbounds | 1.6.3.17 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.17.2 | Bound weighted Phi at 2 by its column target at load 25, width 16 for CellDataV.tbounds | 1.6.3.17 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.17.3 | Bound feeRoot by its column target at load 25, width 16 for CellDataV.tbounds | 1.6.3.17 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.18 | readout_0_25 supplies tgt33 at load 26, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.18.1 | Bound meanRoot by its column target at load 26, width 16 for CellDataV.tbounds | 1.6.3.18 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.18.2 | Bound weighted Phi at 2 by its column target at load 26, width 16 for CellDataV.tbounds | 1.6.3.18 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.18.3 | Bound feeRoot by its column target at load 26, width 16 for CellDataV.tbounds | 1.6.3.18 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.19 | readout_0_26 supplies tgt33 at load 27, width 16 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.19.1 | Bound meanRoot by its column target at load 27, width 16 for CellDataV.tbounds | 1.6.3.19 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.19.2 | Bound weighted Phi at 2 by its column target at load 27, width 16 for CellDataV.tbounds | 1.6.3.19 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.19.3 | Bound feeRoot by its column target at load 27, width 16 for CellDataV.tbounds | 1.6.3.19 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.20 | readout_1_11 supplies tgt33 at load 12, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.20.1 | Bound meanRoot by its column target at load 12, width 32 for CellDataV.tbounds | 1.6.3.20 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.20.2 | Bound weighted Phi at 2 by its column target at load 12, width 32 for CellDataV.tbounds | 1.6.3.20 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.20.3 | Bound feeRoot by its column target at load 12, width 32 for CellDataV.tbounds | 1.6.3.20 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.21 | readout_1_12 supplies tgt33 at load 13, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.21.1 | Bound meanRoot by its column target at load 13, width 32 for CellDataV.tbounds | 1.6.3.21 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.21.2 | Bound weighted Phi at 2 by its column target at load 13, width 32 for CellDataV.tbounds | 1.6.3.21 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.21.3 | Bound feeRoot by its column target at load 13, width 32 for CellDataV.tbounds | 1.6.3.21 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.22 | readout_1_13 supplies tgt33 at load 14, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.22.1 | Bound meanRoot by its column target at load 14, width 32 for CellDataV.tbounds | 1.6.3.22 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.22.2 | Bound weighted Phi at 2 by its column target at load 14, width 32 for CellDataV.tbounds | 1.6.3.22 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.22.3 | Bound feeRoot by its column target at load 14, width 32 for CellDataV.tbounds | 1.6.3.22 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.23 | readout_1_14 supplies tgt33 at load 15, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.23.1 | Bound meanRoot by its column target at load 15, width 32 for CellDataV.tbounds | 1.6.3.23 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.23.2 | Bound weighted Phi at 2 by its column target at load 15, width 32 for CellDataV.tbounds | 1.6.3.23 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.23.3 | Bound feeRoot by its column target at load 15, width 32 for CellDataV.tbounds | 1.6.3.23 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.24 | readout_1_15 supplies tgt33 at load 16, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.24.1 | Bound meanRoot by its column target at load 16, width 32 for CellDataV.tbounds | 1.6.3.24 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.24.2 | Bound weighted Phi at 2 by its column target at load 16, width 32 for CellDataV.tbounds | 1.6.3.24 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.24.3 | Bound feeRoot by its column target at load 16, width 32 for CellDataV.tbounds | 1.6.3.24 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.25 | readout_1_16 supplies tgt33 at load 17, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.25.1 | Bound meanRoot by its column target at load 17, width 32 for CellDataV.tbounds | 1.6.3.25 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.25.2 | Bound weighted Phi at 2 by its column target at load 17, width 32 for CellDataV.tbounds | 1.6.3.25 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.25.3 | Bound feeRoot by its column target at load 17, width 32 for CellDataV.tbounds | 1.6.3.25 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.26 | readout_1_17 supplies tgt33 at load 18, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.26.1 | Bound meanRoot by its column target at load 18, width 32 for CellDataV.tbounds | 1.6.3.26 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.26.2 | Bound weighted Phi at 2 by its column target at load 18, width 32 for CellDataV.tbounds | 1.6.3.26 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.26.3 | Bound feeRoot by its column target at load 18, width 32 for CellDataV.tbounds | 1.6.3.26 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.27 | readout_1_18 supplies tgt33 at load 19, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.27.1 | Bound meanRoot by its column target at load 19, width 32 for CellDataV.tbounds | 1.6.3.27 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.27.2 | Bound weighted Phi at 2 by its column target at load 19, width 32 for CellDataV.tbounds | 1.6.3.27 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.27.3 | Bound feeRoot by its column target at load 19, width 32 for CellDataV.tbounds | 1.6.3.27 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.28 | readout_1_19 supplies tgt33 at load 20, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.28.1 | Bound meanRoot by its column target at load 20, width 32 for CellDataV.tbounds | 1.6.3.28 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.28.2 | Bound weighted Phi at 2 by its column target at load 20, width 32 for CellDataV.tbounds | 1.6.3.28 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.28.3 | Bound feeRoot by its column target at load 20, width 32 for CellDataV.tbounds | 1.6.3.28 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.29 | readout_1_20 supplies tgt33 at load 21, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.29.1 | Bound meanRoot by its column target at load 21, width 32 for CellDataV.tbounds | 1.6.3.29 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.29.2 | Bound weighted Phi at 2 by its column target at load 21, width 32 for CellDataV.tbounds | 1.6.3.29 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.29.3 | Bound feeRoot by its column target at load 21, width 32 for CellDataV.tbounds | 1.6.3.29 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.30 | readout_1_21 supplies tgt33 at load 22, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.30.1 | Bound meanRoot by its column target at load 22, width 32 for CellDataV.tbounds | 1.6.3.30 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.30.2 | Bound weighted Phi at 2 by its column target at load 22, width 32 for CellDataV.tbounds | 1.6.3.30 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.30.3 | Bound feeRoot by its column target at load 22, width 32 for CellDataV.tbounds | 1.6.3.30 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.31 | readout_1_22 supplies tgt33 at load 23, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.31.1 | Bound meanRoot by its column target at load 23, width 32 for CellDataV.tbounds | 1.6.3.31 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.31.2 | Bound weighted Phi at 2 by its column target at load 23, width 32 for CellDataV.tbounds | 1.6.3.31 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.31.3 | Bound feeRoot by its column target at load 23, width 32 for CellDataV.tbounds | 1.6.3.31 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.32 | readout_1_23 supplies tgt33 at load 24, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.32.1 | Bound meanRoot by its column target at load 24, width 32 for CellDataV.tbounds | 1.6.3.32 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.32.2 | Bound weighted Phi at 2 by its column target at load 24, width 32 for CellDataV.tbounds | 1.6.3.32 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.32.3 | Bound feeRoot by its column target at load 24, width 32 for CellDataV.tbounds | 1.6.3.32 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.33 | readout_1_24 supplies tgt33 at load 25, width 32 | 1.6.3 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.33.1 | Bound meanRoot by its column target at load 25, width 32 for CellDataV.tbounds | 1.6.3.33 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.33.2 | Bound weighted Phi at 2 by its column target at load 25, width 32 for CellDataV.tbounds | 1.6.3.33 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.3.33.3 | Bound feeRoot by its column target at load 25, width 32 for CellDataV.tbounds | 1.6.3.33 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTBoundsCells](../../src/Uniform2752ColumnsTBoundsCells.lean) |
| 1.6.4 | Use the three column sums of ColumnsTargets | 1.6 | 6 | astra-w23 | low | S | [Uniform2752ColumnsTargets](../../src/Uniform2752ColumnsTargets.lean) |
| 1.6.5 | Validate the memory-safe replacement for the scalar and store proofs on both roots | 1.6 | 1 | astra-w23 | med | S | bramcohen/astra-w23-product `6263f64d0` |
| 1.6.5.1 | Run the scalar cell modules with the folded selector and compare their exported statement names with the consumers | 1.6.5 | 1 | astra-w23 | low | S | bramcohen/astra-w23-product `6263f64d0` |
| 1.6.5.2 | Check the store equations at the empty set and the assembled scalar rates in the queue | 1.6.5 | 1 | astra-w23 | low | S | bramcohen/astra-w23-product `6263f64d0` |
| 1.6.5.3 | Validate the Narrow rank consumer on both security closures with identical imports | 1.6.5 | 1 | astra-w23 | low | S | bramcohen/astra-w23-product `6263f64d0` |
| 1.6.6 | Apply the aligned table estimates outside isProductCell | 1.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.1 | Aligned cell at load 1, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.1.1 | aligned_mean bounds the linear fee at load 1, width 16 | 1.6.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.1.2 | aligned_fee bounds the true direct fee at load 1, width 16 | 1.6.6.1 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.2 | Aligned cell at load 2, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.2.1 | aligned_mean bounds the linear fee at load 2, width 16 | 1.6.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.2.2 | aligned_fee bounds the true direct fee at load 2, width 16 | 1.6.6.2 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.3 | Aligned cell at load 3, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.3.1 | aligned_mean bounds the linear fee at load 3, width 16 | 1.6.6.3 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.3.2 | aligned_fee bounds the true direct fee at load 3, width 16 | 1.6.6.3 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.4 | Aligned cell at load 4, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.4.1 | aligned_mean bounds the linear fee at load 4, width 16 | 1.6.6.4 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.4.2 | aligned_fee bounds the true direct fee at load 4, width 16 | 1.6.6.4 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.5 | Aligned cell at load 5, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.5.1 | aligned_mean bounds the linear fee at load 5, width 16 | 1.6.6.5 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.5.2 | aligned_fee bounds the true direct fee at load 5, width 16 | 1.6.6.5 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.6 | Aligned cell at load 28, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.6.1 | aligned_mean bounds the linear fee at load 28, width 16 | 1.6.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.6.2 | aligned_fee bounds the true direct fee at load 28, width 16 | 1.6.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.7 | Aligned cell at load 1, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.7.1 | aligned_mean bounds the linear fee at load 1, width 32 | 1.6.6.7 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.7.2 | aligned_fee bounds the true direct fee at load 1, width 32 | 1.6.6.7 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.8 | Aligned cell at load 2, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.8.1 | aligned_mean bounds the linear fee at load 2, width 32 | 1.6.6.8 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.8.2 | aligned_fee bounds the true direct fee at load 2, width 32 | 1.6.6.8 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.9 | Aligned cell at load 3, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.9.1 | aligned_mean bounds the linear fee at load 3, width 32 | 1.6.6.9 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.9.2 | aligned_fee bounds the true direct fee at load 3, width 32 | 1.6.6.9 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.10 | Aligned cell at load 4, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.10.1 | aligned_mean bounds the linear fee at load 4, width 32 | 1.6.6.10 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.10.2 | aligned_fee bounds the true direct fee at load 4, width 32 | 1.6.6.10 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.11 | Aligned cell at load 5, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.11.1 | aligned_mean bounds the linear fee at load 5, width 32 | 1.6.6.11 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.11.2 | aligned_fee bounds the true direct fee at load 5, width 32 | 1.6.6.11 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.12 | Aligned cell at load 6, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.12.1 | aligned_mean bounds the linear fee at load 6, width 32 | 1.6.6.12 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.12.2 | aligned_fee bounds the true direct fee at load 6, width 32 | 1.6.6.12 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.13 | Aligned cell at load 7, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.13.1 | aligned_mean bounds the linear fee at load 7, width 32 | 1.6.6.13 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.13.2 | aligned_fee bounds the true direct fee at load 7, width 32 | 1.6.6.13 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.14 | Aligned cell at load 8, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.14.1 | aligned_mean bounds the linear fee at load 8, width 32 | 1.6.6.14 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.14.2 | aligned_fee bounds the true direct fee at load 8, width 32 | 1.6.6.14 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.15 | Aligned cell at load 27, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.15.1 | aligned_mean bounds the linear fee at load 27, width 32 | 1.6.6.15 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.15.2 | aligned_fee bounds the true direct fee at load 27, width 32 | 1.6.6.15 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.16 | Aligned cell at load 28, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.16.1 | aligned_mean bounds the linear fee at load 28, width 32 | 1.6.6.16 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.16.2 | aligned_fee bounds the true direct fee at load 28, width 32 | 1.6.6.16 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.17 | Aligned cell at load 1, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.17.1 | aligned_mean bounds the linear fee at load 1, width 64 | 1.6.6.17 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.17.2 | aligned_fee bounds the true direct fee at load 1, width 64 | 1.6.6.17 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.18 | Aligned cell at load 2, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.18.1 | aligned_mean bounds the linear fee at load 2, width 64 | 1.6.6.18 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.18.2 | aligned_fee bounds the true direct fee at load 2, width 64 | 1.6.6.18 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.19 | Aligned cell at load 3, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.19.1 | aligned_mean bounds the linear fee at load 3, width 64 | 1.6.6.19 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.19.2 | aligned_fee bounds the true direct fee at load 3, width 64 | 1.6.6.19 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.20 | Aligned cell at load 4, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.20.1 | aligned_mean bounds the linear fee at load 4, width 64 | 1.6.6.20 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.20.2 | aligned_fee bounds the true direct fee at load 4, width 64 | 1.6.6.20 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.21 | Aligned cell at load 5, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.21.1 | aligned_mean bounds the linear fee at load 5, width 64 | 1.6.6.21 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.21.2 | aligned_fee bounds the true direct fee at load 5, width 64 | 1.6.6.21 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.22 | Aligned cell at load 6, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.22.1 | aligned_mean bounds the linear fee at load 6, width 64 | 1.6.6.22 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.22.2 | aligned_fee bounds the true direct fee at load 6, width 64 | 1.6.6.22 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.23 | Aligned cell at load 7, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.23.1 | aligned_mean bounds the linear fee at load 7, width 64 | 1.6.6.23 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.23.2 | aligned_fee bounds the true direct fee at load 7, width 64 | 1.6.6.23 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.24 | Aligned cell at load 8, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.24.1 | aligned_mean bounds the linear fee at load 8, width 64 | 1.6.6.24 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.24.2 | aligned_fee bounds the true direct fee at load 8, width 64 | 1.6.6.24 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.25 | Aligned cell at load 9, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.25.1 | aligned_mean bounds the linear fee at load 9, width 64 | 1.6.6.25 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.25.2 | aligned_fee bounds the true direct fee at load 9, width 64 | 1.6.6.25 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.26 | Aligned cell at load 10, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.26.1 | aligned_mean bounds the linear fee at load 10, width 64 | 1.6.6.26 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.26.2 | aligned_fee bounds the true direct fee at load 10, width 64 | 1.6.6.26 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.27 | Aligned cell at load 11, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.27.1 | aligned_mean bounds the linear fee at load 11, width 64 | 1.6.6.27 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.27.2 | aligned_fee bounds the true direct fee at load 11, width 64 | 1.6.6.27 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.28 | Aligned cell at load 12, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.28.1 | aligned_mean bounds the linear fee at load 12, width 64 | 1.6.6.28 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.28.2 | aligned_fee bounds the true direct fee at load 12, width 64 | 1.6.6.28 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.29 | Aligned cell at load 13, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.29.1 | aligned_mean bounds the linear fee at load 13, width 64 | 1.6.6.29 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.29.2 | aligned_fee bounds the true direct fee at load 13, width 64 | 1.6.6.29 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.30 | Aligned cell at load 14, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.30.1 | aligned_mean bounds the linear fee at load 14, width 64 | 1.6.6.30 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.30.2 | aligned_fee bounds the true direct fee at load 14, width 64 | 1.6.6.30 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.31 | Aligned cell at load 15, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.31.1 | aligned_mean bounds the linear fee at load 15, width 64 | 1.6.6.31 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.31.2 | aligned_fee bounds the true direct fee at load 15, width 64 | 1.6.6.31 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.32 | Aligned cell at load 16, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.32.1 | aligned_mean bounds the linear fee at load 16, width 64 | 1.6.6.32 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.32.2 | aligned_fee bounds the true direct fee at load 16, width 64 | 1.6.6.32 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.33 | Aligned cell at load 17, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.33.1 | aligned_mean bounds the linear fee at load 17, width 64 | 1.6.6.33 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.33.2 | aligned_fee bounds the true direct fee at load 17, width 64 | 1.6.6.33 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.34 | Aligned cell at load 18, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.34.1 | aligned_mean bounds the linear fee at load 18, width 64 | 1.6.6.34 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.34.2 | aligned_fee bounds the true direct fee at load 18, width 64 | 1.6.6.34 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.35 | Aligned cell at load 19, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.35.1 | aligned_mean bounds the linear fee at load 19, width 64 | 1.6.6.35 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.35.2 | aligned_fee bounds the true direct fee at load 19, width 64 | 1.6.6.35 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.36 | Aligned cell at load 20, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.36.1 | aligned_mean bounds the linear fee at load 20, width 64 | 1.6.6.36 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.36.2 | aligned_fee bounds the true direct fee at load 20, width 64 | 1.6.6.36 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.37 | Aligned cell at load 21, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.37.1 | aligned_mean bounds the linear fee at load 21, width 64 | 1.6.6.37 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.37.2 | aligned_fee bounds the true direct fee at load 21, width 64 | 1.6.6.37 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.38 | Aligned cell at load 22, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.38.1 | aligned_mean bounds the linear fee at load 22, width 64 | 1.6.6.38 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.38.2 | aligned_fee bounds the true direct fee at load 22, width 64 | 1.6.6.38 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.39 | Aligned cell at load 23, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.39.1 | aligned_mean bounds the linear fee at load 23, width 64 | 1.6.6.39 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.39.2 | aligned_fee bounds the true direct fee at load 23, width 64 | 1.6.6.39 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.40 | Aligned cell at load 24, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.40.1 | aligned_mean bounds the linear fee at load 24, width 64 | 1.6.6.40 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.40.2 | aligned_fee bounds the true direct fee at load 24, width 64 | 1.6.6.40 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.41 | Aligned cell at load 25, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.41.1 | aligned_mean bounds the linear fee at load 25, width 64 | 1.6.6.41 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.41.2 | aligned_fee bounds the true direct fee at load 25, width 64 | 1.6.6.41 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.42 | Aligned cell at load 26, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.42.1 | aligned_mean bounds the linear fee at load 26, width 64 | 1.6.6.42 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.42.2 | aligned_fee bounds the true direct fee at load 26, width 64 | 1.6.6.42 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.43 | Aligned cell at load 27, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.43.1 | aligned_mean bounds the linear fee at load 27, width 64 | 1.6.6.43 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.43.2 | aligned_fee bounds the true direct fee at load 27, width 64 | 1.6.6.43 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.44 | Aligned cell at load 28, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.44.1 | aligned_mean bounds the linear fee at load 28, width 64 | 1.6.6.44 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.6.44.2 | aligned_fee bounds the true direct fee at load 28, width 64 | 1.6.6.44 | 6 | astra-w23 | low | S | [Uniform2752FinalPProductAssemblyStore](../../src/Uniform2752FinalPProductAssemblyStore.lean) |
| 1.6.7 | Derive the supported hGV2 bound for the built bank via QuietHGVFinal.hGV2_final | 1.6 | 6 | astra-w23 | low | S | [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.7.1 | Bound the flat guard fee by guardFee_flat | 1.6.7 | 6 | astra-w23 | low | S | [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.7.2 | Bound the witness cost | 1.6.7 | 6 | astra-w23 | low | S | [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.7.3 | Bound the fill cost | 1.6.7 | 6 | astra-w23 | low | S | [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.7.4 | Transport runs by bridge_run | 1.6.7 | 6 | astra-w23 | low | S | [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.7.5 | Bound the pending kind counts | 1.6.7 | 6 | astra-w23 | low | S | [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.7.6 | Apply the supported cell guard fee | 1.6.7 | 6 | astra-w23 | low | S | [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.6.7.7 | Sum slot masses | 1.6.7 | 6 | astra-w23 | low | S | [Uniform2752QuietHGVFinal](../../src/Uniform2752QuietHGVFinal.lean) |
| 1.7 | Rename the conditional root, specialize images2752_security_of_bills to the three closed suppliers and inspect the exported type | 1 | 1 | astra-w23 | low | S | [LeanRemaining](LeanRemaining2752.md) |

## 2. Physical cache and menu

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 2 | Physical cache and menu for the installed reader, including success transport to lookup and to compatible signing trials | 1.1 | 3 | astra-w19 | high | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAssembly2752.md |
| 2.1 | Reduce the grant and pool population interface to trial-relative control and inactive eligibility for the new selector | 2 | 3 | astra-w19 | high | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.1.1 | SignedRow.controlReplay equates ordinary and installed trial results at each place | 2.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalControlReplay2752.lean |
| 2.1.1.1 | Active case applies Plan.transfer to the covered path and the two evaluation equalities | 2.1.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalControl2752.lean |
| 2.1.1.1.1 | At a stop compute the same result, at ask rewrite the present entry and recurse on its continuation | 2.1.1.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalControl2752.lean |
| 2.1.1.1.2 | ReplayLive gives every degree at every present rank from live visits and recorded reads (W22) | 2.1.1.1 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceLiveReplay.lean |
| 2.1.1.2 | Inactive case rewrites the whole vector using inactiveVector (W22) | 2.1.1 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceInactiveVector.lean |
| 2.1.1.2.1 | attachedExpanded instantiates the gate at the usable carrier point (W22) | 2.1.1.2 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceVectorRanks.lean |
| 2.1.1.2.2 | lastKeeps preserves the installed queries on D (W22) | 2.1.1.2 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceVectorRanks.lean |
| 2.1.1.2.3 | RecordsLeaf covers every inactive row at the index (W22) | 2.1.1.2 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceInactiveVector.lean |
| 2.1.1.3 | Instantiate the domain and draw hypotheses from the grant construction (W22) | 2.1.1 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceGrantSource.lean |
| 2.1.1.3.1 | Bank.book lies in D for physical menu queries | 2.1.1.3 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NoncePoolScope.lean |
| 2.1.1.3.2 | All installation requests at every key and address lie in D | 2.1.1.3 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NoncePoolScope.lean |
| 2.1.1.3.3 | trialSites lies in D | 2.1.1.3 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NoncePoolScope.lean |
| 2.1.1.3.4 | examinedVisits supplies LiveVisits for grantInput | 2.1.1.3 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceExaminedSource.lean |
| 2.1.1.3.5 | Under Room obtain back and a PoolReadout by poolReadout | 2.1.1.3 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NoncePoolReadout.lean |
| 2.1.2 | Construct a finite Plan from stability of resultAt on physical completions | 2.1 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCylinder2752.md |
| 2.1.2.1 | Active gives success and a realizing reading by projecting the cache predicate | 2.1.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCylinder2752.md |
| 2.1.2.2 | Enumerate the present coordinates of the chosen realization | 2.1.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCylinder2752.md |
| 2.1.2.2.1 | Compute the finite dependent index set of owners, six sites, bounded ranks and eight degrees | 2.1.2.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCylinder2752.md |
| 2.1.2.3 | Test those coordinates in order and return the original result on a full match | 2.1.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCylinder2752.md |
| 2.1.2.3.1 | Compute covered recursively on the matching branch and evaluate run at the ordinary vector | 2.1.2.3 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCylinder2752.md |
| 2.1.2.4 | On a mismatch evaluate resultAt by a full finite read of the new table | 2.1.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCylinder2752.md |
| 2.1.2.4.1 | Reconstruct the table by point updates and check each coordinate at its last write | 2.1.2.4 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCylinder2752.md |
| 2.1.3 | Recover Installed.Controls from equality of resultAt by splitting the two success predicates | 2.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalControl2752.lean |
| 2.1.3.1 | Compute none versus some and inject the product of the present function and rank picks | 2.1.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalControl2752.lean |
| 2.1.4 | Exclude the earlier quantifier over all abstract arrays from this proof | 2.1 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalControl2752.md |
| 2.1.4.1 | stepOne forces equal degree-one labels from equal starting labels at a common site | 2.1.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalControl2752.lean |
| 2.1.4.1.1 | Evaluate the half and quarter trail at degrees zero and one | 2.1.4.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalControl2752.lean |
| 2.1.4.2 | impossibleStep rules out a realization if those successors differ | 2.1.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalControl2752.lean |
| 2.1.4.2.1 | Set one absent initial rank equal to a present rank and flip only its successor | 2.1.4.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalControl2752.md |
| 2.1.5 | Exclude arbitrary witness choice as a purely abstract consequence of live agreement | 2.1 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalControl2752.md |
| 2.1.5.1 | Compute the two picks when a third unread bit chooses between two present ranks, a toy example only | 2.1.5 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalControl2752.md |
| 2.1.6 | Choose a successful physical reading matching only its own present ranks | 2.1 | 3 | astra-w19 | med | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.1 | Use one OnSupport predicate and the same witness in success, observe, chosen, answer and linkedPair | 2.1.6 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.1.1 | Compute its support equality by applying the witness equation at the requested rank and degree | 2.1.6.1 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.2 | Reuse the exact witness on any table matching that support at fixed public inputs | 2.1.6 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.2.1 | Compose the two equalities pointwise and retain the same payment and callback | 2.1.6.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.3 | Derive Controls between actual usable draws assuming common-demand comparison and transfer of eligible witnesses | 2.1.6 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.3.1 | Compute equality T = U of installed tables from keyAt, vectorAway and distinct places | 2.1.6.3 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.3.2 | When both active use both ReplayLive equations at each common present coordinate | 2.1.6.3 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.3.3 | When right inactive use inactiveVector and transport the left witness to obtain right success | 2.1.6.3 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.3.4 | Compare the independently chosen right witness on the intersection and apply proof irrelevance | 2.1.6.3 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.4 | Recover the old consumers of the vector equation using only membership | 2.1.6 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.4.1 | For projectedLabel apply the witness equality exactly at the given membership | 2.1.6.4 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.4.2 | For operandTips use presentBranch at each child and degree seven | 2.1.6.4 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.4.3 | For Extracts apply indexDecoded with the filtered live finset and the observed coordinate values | 2.1.6.4 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.4.4 | Compute the undecoded list as empty and use its empty embedding | 2.1.6.4 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalSupport2752.md |
| 2.1.6.5 | Define E on the ordinary raw table, seed and hash before installing the menu | 2.1.6 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.1.6.5.1 | Use eligibleRing and targetAcross on eligible successful prefixes assuming 5.7.2 builder comparison | 2.1.6.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/AuditReaderUpper2752.md and bramcohen/astra-w22-nonce b037832bd docs/reduction/NonceUpperAcross2752.md, NonceFullPass2752.md and bramcohen/astra-w21-measure 6abafc73e docs/reduction/ReaderUpperAcross2752.md |
| 2.1.6.5.2 | Recover the relevant ordinary deep row-two cells without depending on the chosen witness | 2.1.6.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.1.6.5.3 | Identify public owner root, join and offer answers at the member table | 2.1.6.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPublic2752.md |
| 2.1.6.5.4 | For any eligibility rule on ordinary seed, raw, hash and domain show invariance through the row updates | 2.1.6.5 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.1.6.6 | Prove actual inactive successful payments satisfy E, for the replacement atOffer | 2.1.6 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.1.6.6.1 | Restrict inactiveVector to the actual snapshot after preserving the paid witness | 2.1.6.6 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.1.6.6.2 | Establish CoeffAt, Scheduled, U and PublicAt for inactive payments assuming Fixed | 2.1.6.6 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.1.6.7 | Transport E on a left witness between two members with equal base and agreement away from another place | 2.1.6 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.1.6.7.1 | Transport Scheduled on the common allTrees query list through the installed trials | 2.1.6.7 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.1.6.7.2 | Transport genuine deep operands using actualZeros and away agreement | 2.1.6.7 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.1.6.7.3 | Transport every eligible non-menu answer via DirectGate.read and its away classification | 2.1.6.7 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.1.6.8 | Compare eligible successes by two one-sided replays to a common installed model suffix | 2.1.6 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPreview2752.md and 9b5586cc3 AuditPhysicalMenu_2752 §§1,5 |
| 2.1.6.8.1 | For each reference preview the current tip on the reference hash and show membership in its own successful history | 2.1.6.8 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPreview2752.md |
| 2.1.6.8.2 | Compose each witness equation separately through the common installed physical vector | 2.1.6.8 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPreview2752.md |
| 2.1.6.8.3 | Retain both paired callback observations at the mixed return in 2.4.3 with distinct captures | 2.1.6.8 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPeer2752.md |
| 2.1.6.8.4 | Apply typedUnique from the common right seek and controlOfReturn on the resulting common endpoint | 2.1.6.8 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPreview2752.md |
| 2.1.6.9 | Retarget poolFields and liveSource conditionally on 2.1.6.3 and 2.1.6.6 at the final rows | 2.1.6 | 3 | astra-w19 | med | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.1.6.9.1 | Preserve VectorCache by reflexivity of Uses and the extraRecorded disjunct | 2.1.6.9 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.1.6.9.2 | Pass the inactive premise through grantPopulation and vectorPopulation to ranksOfVector at the same draw | 2.1.6.9 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.1.6.9.3 | Assemble LiveData using examinedVisits, base fields, Controls and memberHide | 2.1.6.9 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.1.6.9.4 | Bind the new requirements after back and PoolReadout and specialize to scanInput of returnInput | 2.1.6.9 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.1.6.9.5 | Keep the member binder in SupplierEvidence for provenance and apply returnsOfShots under W22 section 5 obligations | 2.1.6.9 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.1.6.9.6 | Apply poolReadout with Room for the changed plan from section 5 and recompute the bound with both trial premises | 2.1.6.9 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMigration2752.md |
| 2.2 | Supply physical cache data and conditional menu agreement for CacheEvidence | 2 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceSupplier.lean |
| 2.2.1 | Cache.install supplies the five Supplied fields by projection | 2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.1.1 | Compute profile from the base profile | 2.2.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.1.2 | Compute cap from the base cap | 2.2.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.1.3 | Compute active from success and the required label tests | 2.2.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.1.4 | Compute visits as Cache.examined | 2.2.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.1.5 | Compute hidden by checking slot validity and the hide predicate | 2.2.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.2 | For two usable draws with common base and answers away from p supply Agrees at active z distinct from p | 2.2 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceLiveAgreement.lean |
| 2.2.2.1 | Compare success by the first component of Controls from 2.1 | 2.2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalControl2752.lean |
| 2.2.2.2 | Compare ordered labels at each slot using matching live rank sets and ReplayLive on each trial | 2.2.2 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceLiveAgreement.lean |
| 2.2.2.2.1 | Compute lookupAt by injectivity of packed position | 2.2.2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceVectorView.lean |
| 2.2.2.2.2 | observedFst and Block.labels_at enumerate precisely the ordered present values | 2.2.2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalVector2752.lean |
| 2.2.2.2.3 | Identify the two trial label arrays on the shared slots using the base and away agreement (W22) | 2.2.2.2 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceAwayVector.lean |
| 2.2.2.3 | Compare chosen labels via equality of picks and the matching selected value | 2.2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalVector2752.lean |
| 2.2.2.3.1 | chosenAt and chosenMem project the selected present label from the same reading | 2.2.2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalVector2752.lean |
| 2.2.2.4 | For every history and slot compare hide by grant hiding (W22) | 2.2.2 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceGrantSource.lean |
| 2.2.2.4.1 | poolFields transports raw, release, profile and cap using memberRaw and memberTape (W22) | 2.2.2.4 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NoncePoolFields.lean |
| 2.2.2.4.2 | Convert message site membership in D to access to the relevant answers (W22) | 2.2.2.4 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceGrantSource.lean |
| 2.2.3 | Supplied.matchOf transports slotInfo and active status to the other menu | 2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.3.1 | Agrees.active rewrites success and labels | 2.2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.3.2 | Cache.live_iff reduces live to active by position injectivity | 2.2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.3.3 | Agrees.valid rewrites live, labels and chosen | 2.2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.3.4 | Agrees.picked splits the variable slot and validity tests including the fallback branch | 2.2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLocal2752.lean |
| 2.2.4 | Give exact reader requests and examined visits on the chosen physical vector | 2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalRequests2752.lean |
| 2.2.4.1 | answerAt decodes a ring request at its packed position | 2.2.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalRequests2752.lean |
| 2.2.4.2 | validAt checks column membership and a selected value | 2.2.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalRequests2752.lean |
| 2.2.4.3 | unary_mem computes membership for a positive degree | 2.2.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalRequests2752.lean |
| 2.2.4.4 | binary_iff computes the ordered linked pair read | 2.2.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalRequests2752.lean |
| 2.2.4.5 | Cache.visits combines OtherVisits with fixed and variable slot cases | 2.2.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalVisits2752.lean |
| 2.2.4.5.1 | Compute source_eq, variable_at and fixed_at by the slot predicate | 2.2.4.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSupplier2752.lean |
| 2.2.4.5.2 | Compute Cache.one and Cache.pair at the actual examined values | 2.2.4.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSupplier2752.lean |
| 2.2.5 | Supply the physical filled slots behind each successful snapshot | 2.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLive2752.lean |
| 2.2.5.1 | Snapshot.filled reads every present rank using its preseek operands and retained history | 2.2.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLive2752.lean |
| 2.2.5.1.1 | For a quarter compute its cell index from the owner, side and nonce | 2.2.5.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLive2752.lean |
| 2.2.5.1.2 | For a half use a retained pointer with both ordered child links at Width.coord | 2.2.5.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalLive2752.lean |
| 2.2.5.2 | Snapshot.realOperands identifies both initial quarter triples with physicalZeros (W22) | 2.2.5 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceRealOperands.lean |
| 2.2.5.2.1 | signerRows gives seed and parent equations for the stored descent (W22) | 2.2.5.2 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceDeepRows.lean |
| 2.2.5.2.2 | AllRows.replayAll and copiedLabel recover all row-two operands (W22 and W12) | 2.2.5.2 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceAllRows.lean |
| 2.2.5.2.3 | physicalRowZeros computes the two limb projections and the high limb bound | 2.2.5.2 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceRealOperands.lean |
| 2.2.5.3 | quarterRank gives AtRank from the operands and chain header | 2.2.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalRank2752.lean |
| 2.2.5.3.1 | Evaluate the site, right high limb bound and starting binary input at the rank | 2.2.5.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalRank2752.lean |
| 2.2.5.4 | halfRank gives AtRank from both stored quarter nodes and the half nonce | 2.2.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalRank2752.lean |
| 2.2.5.4.1 | Evaluate the ordered child coordinates and join their terminal nodes | 2.2.5.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalRank2752.lean |
| 2.2.5.5 | Fill.stored recovers every requested degree by replaying its chain | 2.2.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalReplay2752.lean |
| 2.2.5.5.1 | Compute walk_zero, walk_top and walk_next from the definition of the saved walk | 2.2.5.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalReplay2752.lean |
| 2.2.5.5.2 | Induct on the degree with node_top and node_next to obtain node_eq | 2.2.5.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalReplay2752.lean |
| 2.2.5.6 | AtRank.transfer preserves a live fill across two hashes with LocalReads | 2.2.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalTransport2752.lean |
| 2.2.5.6.1 | readsOff restricts away agreement to a distinct leaf | 2.2.5.6 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalTransport2752.lean |
| 2.2.5.6.2 | AtSite.chainHeader and Chain.allowed place each chain call in Bank.book | 2.2.5.6 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalTransport2752.lean |
| 2.2.5.6.3 | replayAt applies answer equality at every called query | 2.2.5.6 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalTransport2752.lean |
| 2.3 | From an actual ReturnedOffer recover the successful physical snapshot and its picked ranks | 2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.1 | snapshotOfReturned constructs Realized and ForPaid with the very same paid record | 2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.1.1 | ReturnedOffer.keptHead supplies the retained opening at the selected callback (W12) | 2.3.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/R9aPaymentSplit2752.lean |
| 2.3.1.2 | Obtain History and OrdinaryRows from OwnerView.origins and the logged first seek | 2.3.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogRetainedOwner2752.lean |
| 2.3.1.3 | Compute header as 256 times Packets.pos plus 231 without 64-bit wrap | 2.3.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.1.4 | snapshotSize compares owner counts using the three possible heights | 2.3.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.2 | ReturnedOffer.pairedHit extracts the physical and model returns from a single launch | 2.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.2.1 | firstSeeksWithRows derives the front and ordinary rows from Launch and RingCut.facts (W12) | 2.3.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.2.2 | Live.pairedSeeksHit returns a paired success or simultaneous retries in budget | 2.3.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Induction2752.lean |
| 2.3.2.2.1 | Front.cross uses the same front and startupBanksOfPaid on the diagonal | 2.3.2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OfferPair2752.lean |
| 2.3.2.2.2 | initialBudget applies the suffix induction of 2.5 to the initial paired inventory | 2.3.2.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Base2752.lean |
| 2.3.2.2.3 | Evaluate initial rank and credits under both cycle bounds | 2.3.2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Base2752.lean |
| 2.3.2.3 | A physical success excludes the retry arm | 2.3.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.2.3.1 | Compose the selected prefix with packed and the retry prefix with ownerCut | 2.3.2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.2.3.2 | sameOwnerEnd compares endpoints at the sum of the two prefix lengths | 2.3.2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.2.3.3 | Evaluate issued at the packed and log endpoints to get opposite booleans | 2.3.2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.2.4 | typedUnique identifies the original selected state with the paired successful state | 2.3.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalUnique2752.lean |
| 2.3.2.4.1 | Compare two prefix lengths by totality and observe the shorter endpoint | 2.3.2.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalUnique2752.lean |
| 2.3.2.4.2 | noLaterTyped excludes a second typed return within the dry packing suffix | 2.3.2.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Packed2752.lean |
| 2.3.2.4.2.1 | FinalDry checks every intermediate program counter against the successful return address | 2.3.2.4.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Packed2752.lean |
| 2.3.2.4.2.2 | At and after the packed stop compute the unchanged endpoint | 2.3.2.4.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Packed2752.lean |
| 2.3.2.5 | ModelRun composes jump, permittedRun and the successful right suffix | 2.3.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.2.5.1 | Compute 1 + 33688579 = 33688580 and retain 84845 cycles for packing | 2.3.2.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalHit2752.lean |
| 2.3.3 | Build actual cache History through all owner visits and retries | 2.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerCache2752.lean |
| 2.3.3.1 | History.empty sets the retained slot set to empty with initial copy equations | 2.3.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerCache2752.lean |
| 2.3.3.2 | Quarter births record the ordered input pair, nonce and unary walk | 2.3.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerQuarterFill2752.lean |
| 2.3.3.2.1 | coldRunBorn identifies the writes of a cold quarter and its stored mark | 2.3.3.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerQuarterFill2752.lean |
| 2.3.3.2.2 | pairedBorn reuses a warm slot or extends the cold history | 2.3.3.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerQuarterPair2752.lean |
| 2.3.3.2.3 | specSaved and specEnd identify the saved node and the terminal chain word | 2.3.3.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerChain2752.lean |
| 2.3.3.3 | Half births retain both live quarter pointers and the half walk | 2.3.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerHalf2752.lean |
| 2.3.3.3.1 | linkBothBorn writes the two quarter addresses into the half record | 2.3.3.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerHalfLinks2752.lean |
| 2.3.3.3.2 | completeBorn connects the half input and nonce to its terminal node | 2.3.3.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerHalfChain2752.lean |
| 2.3.3.3.3 | fillBothBorn treats the cold and warm branches with the corresponding history | 2.3.3.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerHalf2752.lean |
| 2.3.3.4 | Preserve the history through a complete owner turn | 2.3.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerMenuPair2752.lean |
| 2.3.3.4.1 | turnBorn and bothBorn sequence the two side routes | 2.3.3.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerSides2752.lean |
| 2.3.3.4.2 | routeBorn and runBorn preserve the selected root pair through an append | 2.3.3.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerAppend2752.lean |
| 2.3.3.4.3 | Growth.fresh updates one slot and otherSlots proves disjointness | 2.3.3.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerGrowth2752.lean |
| 2.3.3.4.4 | History.weaken, History.move and Growth.trans compose preserved inputs and live slots | 2.3.3.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerCache2752.lean |
| 2.3.3.5 | History.quarterStored and History.halfStored recover the exact loaded triples at the hit | 2.3.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalFills2752.lean |
| 2.3.3.5.1 | Compute quarterUnique, halfUnique and distinctSlots from the address offsets | 2.3.3.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerSlots2752.lean |
| 2.3.3.5.2 | Transport degree and menu words with copyDegrees and copyMenu | 2.3.3.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerSlots2752.lean |
| 2.3.3.5.3 | linkedReads and copyLoad preserve loads through child addresses | 2.3.3.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderOwnerHalfRead2752.lean |
| 2.3.4 | Snapshot.selectedRank proves every chosen pointer has a present in-range rank | 2.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalCovered2752.lean |
| 2.3.4.1 | OwnerView.allPairs recovers the occupied children down to both owner tips | 2.3.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalPointers2752.lean |
| 2.3.4.1.1 | PairAt.choose evaluates the next branch of the observed path | 2.3.4.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalPointers2752.lean |
| 2.3.4.1.2 | OwnerView.halfRecord supplies the live pointer, table byte and birth index | 2.3.4.1 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalPointers2752.lean |
| 2.3.4.2 | Bound the selected half nonce by the exact width | 2.3.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalWidths2752.lean |
| 2.3.4.2.1 | allocatedTips computes the 616, 274 and 211 tip limits from the last heap row | 2.3.4.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OwnerSpacing2752.lean |
| 2.3.4.2.2 | Spacing.move preserves those interval endpoints under heap updates | 2.3.4.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OwnerSpacing2752.lean |
| 2.3.4.2.3 | SquareTable.bound17 checks the first 548 bytes for width 32 | 2.3.4.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalWidths2752.lean |
| 2.3.4.2.4 | SquareTable.bound15 checks the first 422 bytes for width 64 | 2.3.4.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalWidths2752.lean |
| 2.3.4.2.5 | For width 16 use the Fin 25 bound directly | 2.3.4.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalWidths2752.lean |
| 2.3.4.2.6 | Front.tableHigh and KeptCopy.tableHigh preserve the initial table at each load | 2.3.4.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalChildren2752.lean |
| 2.3.4.3 | History.squareChildren and linkedOfRecord identify the two child slots at that rank | 2.3.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalChildren2752.lean |
| 2.3.4.3.1 | Compute both square table coordinates and check their child widths | 2.3.4.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalChildren2752.lean |
| 2.3.4.4 | covered, pickExists and pickMatches supply present and pointer agreement for all six sites | 2.3.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalCovered2752.lean |
| 2.3.4.4.1 | Evaluate matchesPointer separately for a half pointer and each of its quarter children | 2.3.4.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalChoice2752.lean |
| 2.3.5 | Relate exact model traces to snapshot flags and controls | 2.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalPaired2752.lean |
| 2.3.5.1 | Snapshot.ForPaid.peer obtains the same paid return from CallbackAt.peer | 2.3.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalPaired2752.lean |
| 2.3.5.1.1 | PeerView.flags reads the cached hot bits via Book.cache | 2.3.5.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalPaired2752.lean |
| 2.3.5.1.2 | PeerView.links and copied transport live child pointers using paired records | 2.3.5.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalPaired2752.lean |
| 2.3.5.1.3 | PeerView.observedAt and halfAt transport both selected roots | 2.3.5.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalPaired2752.lean |
| 2.3.5.2 | typedOnCommon compares typed prefixes from equal starts and agreeing intersection queries | 2.3.5 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalUnique2752.lean |
| 2.3.5.2.1 | Apply replay_glue to both traces, then typedUnique from 2.3.2.4 | 2.3.5.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalUnique2752.lean |
| 2.3.5.3 | controlOfTraces and controlOfModel convert equal returns to SameControl | 2.3.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalReturn2752.lean |
| 2.3.5.3.1 | hot_iff gives membership at every slot and SameFlags.link identifies both child links | 2.3.5.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalFlags2752.lean |
| 2.3.5.3.2 | presentEq compares existential half links and quarter membership | 2.3.5.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalFlags2752.lean |
| 2.3.5.3.3 | matchesEq and pickEq compare the two selected pointer predicates and their choices | 2.3.5.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalFlags2752.lean |
| 2.4 | Reduce ShotTransfer to upper comparison across eligible digests and the two-hash owner suffix on the chosen support | 2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalFitted2752.md |
| 2.4.1 | Obtain both paid records at index zero with the same message, digest and place | 2.4 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalFitted2752.md |
| 2.4.1.1 | firstPaid uses the successful root, chosen digest and firstHash reveal (W21) | 2.4.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderInstalledFirstPaid2752.lean |
| 2.4.1.2 | shot_iff converts exact HasOffer to existence of a Shot and back | 2.4.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalTrial2752.lean |
| 2.4.1.2.1 | Project CallbackAt.run or use snapshotOfReturned at the given place | 2.4.1.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalTrial2752.lean |
| 2.4.1.3 | Use first-trial top banks and actual launch prefixes to split the two restricted visits | 2.4.1 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalFitted2752.md |
| 2.4.2 | Obtain common upper success and carry across secrets from 5.7.2 | 2.4 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/AuditReaderUpper2752.md and bramcohen/astra-w22-nonce b037832bd docs/reduction/NonceUpperAcross2752.md, NonceFullPass2752.md and bramcohen/astra-w21-measure 6abafc73e docs/reduction/ReaderUpperAcross2752.md |
| 2.4.2.1 | Transfer the HT3 decision and its carry across the two compatible records | 2.4.2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/AuditReaderUpper2752.md and bramcohen/astra-w22-nonce b037832bd docs/reduction/NonceUpperAcross2752.md, NonceFullPass2752.md and bramcohen/astra-w21-measure 6abafc73e docs/reduction/ReaderUpperAcross2752.md |
| 2.4.2.2 | Transfer the HT2 decision and carry given the HT3 output | 2.4.2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/AuditReaderUpper2752.md and bramcohen/astra-w22-nonce b037832bd docs/reduction/NonceUpperAcross2752.md, NonceFullPass2752.md and bramcohen/astra-w21-measure 6abafc73e docs/reduction/ReaderUpperAcross2752.md |
| 2.4.2.3 | Transfer the HT1 decision and carry given the HT2 output | 2.4.2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/AuditReaderUpper2752.md and bramcohen/astra-w22-nonce b037832bd docs/reduction/NonceUpperAcross2752.md, NonceFullPass2752.md and bramcohen/astra-w21-measure 6abafc73e docs/reduction/ReaderUpperAcross2752.md |
| 2.4.3 | Construct a synchronized owner induction with two answer functions | 2.4 | 3 | astra-w19 | high | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalTraversal2752.md |
| 2.4.3.1 | Equalize the public counters, target, header and heap layout by 2.5 | 2.4.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.4.3.2 | Obtain the required ordinary operands at each reached tip from compatible presecret data | 2.4.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md |
| 2.4.3.2.1 | Compare physical zero projections at the two original installed tables from Fits and bank coverage | 2.4.3.2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md |
| 2.4.3.2.1.1 | Apply actualZeros to each original gate with Attached and Keeps | 2.4.3.2.1 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceSupplierBlocks.lean |
| 2.4.3.2.1.2 | Rewrite the two quarter equations to the common ordinary seed and table | 2.4.3.2.1 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md |
| 2.4.3.2.1.3 | Carry both equalities through firstHash by classifying all seed and deep reads away from tag three | 2.4.3.2.1 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.4.3.2.2 | Derive equality of decoded menu triples from equal projected replies and the high bound | 2.4.3.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md |
| 2.4.3.2.2.1 | decodeTriple computes the projected unpacked label | 2.4.3.2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceLimb.lean |
| 2.4.3.2.2.2 | limbsUnique reconstructs each triple with high word below two | 2.4.3.2.2 | 5 | astra-w19 | low | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceCanonical.lean |
| 2.4.3.2.2.3 | Compute the high word as residue modulo 131 shifted right seven bits | 2.4.3.2.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md |
| 2.4.3.2.3 | Prove the control decisions and lengths are independent of unused bits throughout a real cold fill | 2.4.3.2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md |
| 2.4.3.3 | Replace unrestricted same-hash transitions by checks on exactly reached menu cells | 2.4.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md and 9b5586cc3 AuditPhysicalMenu_2752 §§1,5 |
| 2.4.3.3.1 | Use the chosen eligible reference in place of the supplied left shot and relate its hot ranks to its suffix | 2.4.3.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPreview2752.md |
| 2.4.3.3.2 | For a cold quarter synchronize the two binary operands and each unary degree | 2.4.3.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md |
| 2.4.3.3.3 | For a cold half synchronize the two ordered child nodes and each unary degree | 2.4.3.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md |
| 2.4.3.3.4 | Preserve common pointers and roots and separate mark bounds at warm hits | 2.4.3.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalCold2752.md |
| 2.4.3.3.5 | Carry a fixed subset of the post-tip live slots to the successful endpoint, even for discarded probes | 2.4.3.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPreview2752.md and 9b5586cc3 AuditPhysicalMenu_2752 §§1,5 |
| 2.4.3.4 | Preserve search order and bucket traversal across the two installations | 2.4.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalTraversal2752.md |
| 2.4.3.4.1 | Synchronize each match index, link and counted insertion | 2.4.3.4 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalTraversal2752.md |
| 2.4.3.4.2 | Synchronize full nodes, exhausted buckets and parent resume addresses | 2.4.3.4 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalTraversal2752.md |
| 2.4.3.5 | Transfer every offer decision including rejection and retry | 2.4.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPublic2752.md |
| 2.4.3.5.1 | OfferAt.allowed classifies the callback query by leaf and tag | 2.4.3.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Offers2752.lean |
| 2.4.3.5.2 | DirectGate.read gives tag-four equality given Fixed, Attached, Keeps and bank coverage (5.7.3) | 2.4.3.5 | 5 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd src/Uniform2752NonceDirectGate.lean |
| 2.4.3.5.2.1 | Supply recorded and fixed for each Direct packet in the constructed menu (5.7.3.2) | 2.4.3.5.2 | 3 | astra-w19 | med | S | bramcohen/astra-w22-nonce b037832bd docs/reduction/NonceDirect2752.md |
| 2.4.3.5.2.2 | Transfer the equality to the two normalized firstHash calls (5.7.3.3) | 2.4.3.5.2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEligible2752.md |
| 2.4.3.5.3 | Compute the same status from equal target, replies and padding, then compare veto and count | 2.4.3.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalPublic2752.md |
| 2.4.3.6 | Prove the two-hash suffix respects both cycle budgets | 2.4.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalTraversal2752.md |
| 2.4.3.6.1 | Recheck the descent and resume inequalities for the common rank and slot count | 2.4.3.6 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalTraversal2752.md |
| 2.4.4 | Exclude the retry branch on the right by the successful left endpoint | 2.4 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalFitted2752.md |
| 2.4.4.1 | Apply the disjoint endpoint calculation of 2.3.2.3 to the paired suffix | 2.4.4 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalFitted2752.md |
| 2.4.4.2 | Pack the right typed state and convert its issued model result to a right Shot | 2.4.4 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalFitted2752.md |
| 2.4.5 | Reconcile this comparison with the narrower Source.Fits hypotheses at the caller in 5.7.1 | 2.4 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalFitted2752.md |
| 2.4.5.1 | Apply rankMembers at each signing menu and show firstHash preserves the whole vector via ringRowAt | 2.4.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalFitted2752.md |
| 2.5 | A5.offerAcrossCut transfers HasOffer in both directions at the same key, place and upper carry with equal permitted replies | 2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalRows2752.md |
| 2.5.1 | Obtain first seeks from the two Launch and RingCut records | 2.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.1.1 | Evaluate RingCut.facts for each launch to obtain nextReady, three true flags and arrival | 2.5.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/R9aPaymentChain2752.lean |
| 2.5.1.2 | Apply firstSeeksWithRows separately, keeping the two physical starts and two model starts | 2.5.1 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogRingReadSeek2752.lean |
| 2.5.1.3 | Use place equality to rewrite the right height and packet address | 2.5.1 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.2 | Pair the left physical first seek with the other digest's model first seek | 2.5 | 3 | astra-w19 | med | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.1 | Derive OfferBase from the common tag, packed position and target | 2.5.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.1.1 | Front.offers computes the two header words from the ring coordinates | 2.5.2.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Offers2752.lean |
| 2.5.2.1.2 | Use AtSeek.saved at 0x18f0 and Front.target to compare the two target words | 2.5.2.1 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.2 | Build InitialPair from independent SearchStart.installed records | 2.5.2 | 3 | astra-w19 | med | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md and 9b5586cc3 SignLogA5OwnerReview2752 |
| 2.5.2.2.1 | Apply paired and alike to the two ready frames and compare limits and moduli | 2.5.2.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.2.2 | Read the zero cursors and both 64-entry empty head arrays | 2.5.2.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.2.3 | Compute addresses 0x2008 and 0x100008 from the common packet word | 2.5.2.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.3 | Establish Held at the two starts from fresh counters, preserved tables and reflexive frames | 2.5.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.3.1 | Compare counts, pads and the initial strict bound of 14 | 2.5.2.3 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.4 | Build Both and Seeking at the root with separate vacant and fixed records | 2.5.2 | 3 | astra-w19 | med | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md and 9b5586cc3 SignLogA5OwnerReview2752 |
| 2.5.2.4.1 | Use Cache.empty and Origins.empty with the left OrdinaryRows | 2.5.2.4 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.4.2 | Combine firstFixed headers, root modulus, paired directories and zero live counts | 2.5.2.4 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.4.3 | Supply both root PCs, pointers, spacing, initial resting states and control words | 2.5.2.4 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.2.4.4 | Supply MenuData from SameLabels, common high memory and right-side degree bytes | 2.5.2.4 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.3 | Equalize the owner menu inputs across messages, digest paths and salts | 2.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalRows2752.md |
| 2.5.3.1 | Prove Stores.Menu.High across different initial messages | 2.5.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.3.1.1 | Each Front.tableHigh recovers the sign input table and each isolated frame preserves it | 2.5.3.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalChildren2752.lean |
| 2.5.3.1.2 | Compute independence of all installed bytes above 0xff6000 from the message | 2.5.3.1 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.3.2 | Obtain SameLabels on all first-seek row-two lanes before knowing right success | 2.5.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalRows2752.md |
| 2.5.3.2.1 | Use StoredLog height and the physical ring position for the header, without a retained signature | 2.5.3.2 | 4 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalRows2752.md and bramcohen/astra-w22-nonce e1125ad38 docs/reduction/NonceServiceAudit2752.md (beforeOwner) |
| 2.5.3.2.2 | Replace full Params by the saved cap byte, header and zero pad carried by each Frame | 2.5.3.2 | 4 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalRows2752.md and bramcohen/astra-w22-nonce e1125ad38 docs/reduction/NonceServiceAudit2752.md (beforeOwner) |
| 2.5.3.2.3 | For two hashes compare the allowed seed reads at the shared key and place | 2.5.3.2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalRows2752.md |
| 2.5.3.2.4 | For two hashes compare each parent request, close operation and projected limb | 2.5.3.2 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalRows2752.md |
| 2.5.3.2.5 | Replay the two DescentLogs separately through the common row-two node array | 2.5.3.2 | 4 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalRows2752.md and bramcohen/astra-w22-nonce e1125ad38 docs/reduction/NonceServiceAudit2752.md (beforeOwner) |
| 2.5.3.2.6 | Recover every Row2.Lane equality from projected node equality and both high bounds | 2.5.3.2 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalInputs2752.md |
| 2.5.3.2.6.1 | Compute Lane offsets 0, 8 and 16 and apply limbsUnique componentwise | 2.5.3.2.6 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalInputs2752.md |
| 2.5.3.2.6.2 | Recover both high bounds without requiring the second successful opening | 2.5.3.2.6 | 4 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalRows2752.md and bramcohen/astra-w22-nonce e1125ad38 docs/reduction/NonceServiceAudit2752.md (beforeOwner) |
| 2.5.3.2.7 | SameLabels.move transports the copied labels through each kept suffix | 2.5.3.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogRingTwinSearch2752.lean |
| 2.5.4 | Live.progress compares owner suffixes with distinct digest paths under one answer function | 2.5 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Induction2752.lean |
| 2.5.4.1 | Cross packs the two fronts, shared OfferBase, position and right startup bank | 2.5.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OfferPair2752.lean |
| 2.5.4.2 | Strong induction on Reserve.rank covers every Boundary | 2.5.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Induction2752.lean |
| 2.5.4.2.1 | Split each seek by full versus room, then inner versus tip | 2.5.4.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Induction2752.lean |
| 2.5.4.2.2 | At an idle inner node descend and decrease the rank (A5) | 2.5.4.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Induction2752.lean |
| 2.5.4.2.3 | At a paused node handle a match or resume with a smaller rank (A5) | 2.5.4.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Induction2752.lean |
| 2.5.4.2.4 | At a tip read independent menu parameters and use both OfferAt records | 2.5.4.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5TipReturn2752.lean |
| 2.5.4.2.5 | At a full node establish the common retry cut (A5) | 2.5.4.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Induction2752.lean |
| 2.5.4.2.6 | At a fresh return follow the directory and descriptor invariants to the next cut (A5) | 2.5.4.2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5Induction2752.lean |
| 2.5.4.3 | Process the root bucket with paired callbacks | 2.5.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5BucketLoop2752.lean |
| 2.5.4.3.1 | Empty bucket computes the two increments and remaining budget | 2.5.4.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5BucketReach2752.lean |
| 2.5.4.3.2 | Nonempty scan preserves the occupied roots and yields matching query words | 2.5.4.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5BucketLoop2752.lean |
| 2.5.4.3.3 | Evidence.hit derives AllReads for any right owner path with the same place | 2.5.4.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5BucketReads2752.lean |
| 2.5.4.3.3.1 | Compute Starts from the ordered left and right suppliers | 2.5.4.3.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5BucketReads2752.lean |
| 2.5.4.3.3.2 | Apply Book.offerReads twice after substituting the height | 2.5.4.3.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5BucketReads2752.lean |
| 2.5.4.3.4 | Cross.offerPair synchronizes the selection, resume and retry arms | 2.5.4.3 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OfferPair2752.lean |
| 2.5.4.3.4.1 | Roots.agree compares the two occupied child words, tag, position, count, target, padding and veto | 2.5.4.3.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OfferPair2752.lean |
| 2.5.4.3.4.2 | Physical typed return uses its own SavedSlots, opening bounds and header | 2.5.4.3.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OfferPair2752.lean |
| 2.5.4.3.4.3 | Model typed return uses its own Prepared, digest path, bank and caller | 2.5.4.3.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OfferPair2752.lean |
| 2.5.4.3.4.4 | The resumed states copy the same position and decrease remaining slots | 2.5.4.3.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OfferPair2752.lean |
| 2.5.4.4 | Propagate both cycle inequalities through the rank and callback credit recurrences (A5) | 2.5.4 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OfferStep2752.lean |
| 2.5.4.4.1 | Evaluate the two branch inequalities for 84845 reserved cycles or the retry allowance | 2.5.4.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/SignLogA5OfferStep2752.lean |
| 2.5.5 | Extract the second successful owner result | 2.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.5.1 | Instantiate Progress.run at the mixed initial seek and weaken to the two budgets | 2.5.5 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalMixed2752.md |
| 2.5.5.2 | Exclude simultaneous retries by comparing the left selected prefix and endpoint | 2.5.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.5.3 | Replay the right permitted suffix under the second answer function | 2.5.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.5.3.1 | Compare replies at each member of the model trace using place equality | 2.5.5.3 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.5.3.2 | Recover the same prefix endpoint, length and query list after the hash change | 2.5.5.3 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.5.4 | Prepend the second jump and permittedRun to construct a ModelRun | 2.5.5 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.5.5 | ModelRun.won computes r0 success by packing the typed endpoint under the cycle limit | 2.5.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSuccess2752.lean |
| 2.5.5.6 | Combine the three true upper flags and model success to eliminate ringSplit failure | 2.5.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.5.7 | Reverse the two trials and symmetrize the agreement and carry equations | 2.5.5 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.6 | Conditional on ringAcross apply offerAcrossCut to normalized lookup using firstHash_off | 2.5 | 3 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.6.1 | ringAcross (4.5.2) gives the second upper success and carry at a fixed key (W21) | 2.5.6 | 3 | astra-w19 | med | S | bramcohen/astra-w21-measure 6abafc73e docs/reduction/ReaderUpperAcross2752.md |
| 2.5.6.2 | Compute that every permitted owner query has tag different from three | 2.5.6 | 3 | astra-w19 | low | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalAcross2752.md |
| 2.5.6.3 | firstHash_off preserves each such answer under digest replacement | 2.5.6 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderInstalledFirstPaid2752.lean |
| 2.6 | Compare two fixed-key, fixed-message shots away from one changed leaf | 2 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalEntry2752.lean |
| 2.6.1 | entryWords compares startup states, salt and digest at equal paid indices | 2.6 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalEntry2752.lean |
| 2.6.1.1 | Evaluate common startup calls and the no-row seed, then apply nonce_index | 2.6.1 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalEntry2752.lean |
| 2.6.2 | ownerCarryAway and modelEntryAway compare all reached upper stages | 2.6 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalEntry2752.lean |
| 2.6.2.1 | cleanUpper rewrites the called answers by disjointness of the upper and leaf addresses | 2.6.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalEntry2752.lean |
| 2.6.2.2 | Evaluate ownerStart at the shared startup, salt, digest, place and target | 2.6.2 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalEntry2752.lean |
| 2.6.3 | hasOffer_iff equates physical success and successful restricted visit under a top bank | 2.6 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSuccess2752.lean |
| 2.6.3.1 | ReturnedOffer.visitSuccess evaluates the three true flags and ModelRun.won | 2.6.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSuccess2752.lean |
| 2.6.3.2 | paidSplit excludes the disjoint failure constructor on successful evaluation (W12) | 2.6.3 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/R9aPaymentSplit2752.lean |
| 2.6.4 | successAway compares acceptance and rejection using awayVisit and the two top banks | 2.6 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSuccess2752.lean |
| 2.6.4.1 | Apply eval_eq_of_qall at the unchanged leaf, then substitute all visit arguments | 2.6.4 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSuccess2752.lean |
| 2.6.5 | pairedFirst constructs normalized trials with the same chosen digest | 2.6 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSuccess2752.lean |
| 2.6.5.1 | root_common transfers the root result under away agreement | 2.6.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSuccess2752.lean |
| 2.6.5.2 | firstHashAway compares reveal_here and reveal_other at the common index | 2.6.5 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalSuccess2752.lean |
| 2.6.6 | firstShotControl obtains the same control for every pair of exact successful readings | 2.6 | 5 | astra-w19 | med | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalTrial2752.lean |
| 2.6.6.1 | Shot.trace keeps the original paid witness and permitted trace | 2.6.6 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalTrial2752.lean |
| 2.6.6.2 | Shot.control applies controlAway to the common entry and trace intersection | 2.6.6 | 5 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 src/ReaderPhysicalTrial2752.lean |
| 2.7 | Account for the physical reader contribution to the global 32 MiB and entry limits | 2 | 2 | astra-w19 | high | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEstimate2752.md and bramcohen/astra-w23-census d0a1a1af5 docs/reduction/ResourceLedger2752.md sample R, provisional only |
| 2.7.1 | Direct source count at d6e732d35 for ReaderPhysical, ReaderMenu and ReaderOwner files ending 2752.lean is 53 files and 214506 bytes | 2.7 | 2 | astra-w19 | low | S | bramcohen/astra-w19-supplier d6e732d35 source byte count, three named prefixes |
| 2.7.2 | Trace the actual theorem closure, deduplicate shared A5, W12 and W22 dependencies and remove unused variants | 2.7 | 2 | astra-w19 | med | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEstimate2752.md and bramcohen/astra-w23-census d0a1a1af5 docs/reduction/ResourceLedger2752.md sample R, provisional only |
| 2.7.3 | Package the surviving declarations and verify marginal bytes and entry count in the final submission | 2.7 | 2 | astra-w19 | high | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEstimate2752.md and bramcohen/astra-w23-census d0a1a1af5 docs/reduction/ResourceLedger2752.md sample R, provisional only |
| 2.8 | Account for physical reader verification in the global ten-hour run | 2 | 2 | astra-w19 | high | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEstimate2752.md and bramcohen/astra-w23-census d0a1a1af5 docs/reduction/ResourceLedger2752.md sample R, provisional only |
| 2.8.1 | Record each reachable module's elapsed time and dependencies in a clean queued run | 2.8 | 2 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEstimate2752.md and bramcohen/astra-w23-census d0a1a1af5 docs/reduction/ResourceLedger2752.md sample R, provisional only |
| 2.8.2 | Compute schedule cost with shared dependencies counted once and any serial work included | 2.8 | 2 | astra-w19 | high | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEstimate2752.md and bramcohen/astra-w23-census d0a1a1af5 docs/reduction/ResourceLedger2752.md sample R, provisional only |
| 2.9 | Check the 24 GiB aggregate memory gate for the reachable physical reader closure | 2 | 2 | astra-w19 | med | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEstimate2752.md and bramcohen/astra-w23-census d0a1a1af5 docs/reduction/ResourceLedger2752.md sample R, provisional only |
| 2.9.1 | Collect peak memory on the target verification environment for every reached module | 2.9 | 2 | astra-w19 | med | S | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEstimate2752.md and bramcohen/astra-w23-census d0a1a1af5 docs/reduction/ResourceLedger2752.md sample R, provisional only |
| 2.9.2 | Split any failing module and recompute the affected closure, runtime and peaks | 2.9 | 2 | astra-w19 | med | M | bramcohen/astra-w19-supplier a8a7db619 docs/reduction/ReaderPhysicalEstimate2752.md and bramcohen/astra-w23-census d0a1a1af5 docs/reduction/ResourceLedger2752.md sample R, provisional only |

## 3. Heavy bill

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 3 | Close hH1 by LargePort.heavy_of_retained with 10^6 × largeBill coreHeavy ≤ 71358/100 | 1.3 | 6 | astra-w20 | low | S | Uniform2752LargeRetained.lean |
| 3.1 | sweepRetained for 78 live rows q ≥ 46 including sweepCharge | 3 | 4 | astra-w20 | med | M | RetainedRows2752.md §2 |
| 3.1.1 | Identify regular ∩ sweepAllowed with retained sweep histories | 3.1 | 4 | astra-w20 | low | S | RetainedRows2752.md §1 |
| 3.1.1.1 | Identify physical center counts at dates 0,4 and 8+4b by unfolding the hit sets (direct computation) | 3.1.1 | 4 | astra-w20 | low | S | RetainedRows2752.md §1 |
| 3.1.1.2 | Expand block_arrivals into the four outside-to-inside tests including the last turn (direct computation) | 3.1.1 | 4 | astra-w20 | low | S | RetainedRows2752.md §1 |
| 3.1.1.3 | Enumerate relative directions over four turns to rule out repeated entrances for one index (direct computation) | 3.1.1 | 4 | astra-w20 | med | S | RetainedRows2752.md §1 |
| 3.1.1.4 | Complement the four disjuncts to obtain caps 29,15,12,14 with multiplicities by index (direct computation) | 3.1.1 | 4 | astra-w20 | low | S | RetainedRows2752.md §1 |
| 3.1.1.5 | Specialize the sweep history argument to endpoints true false throughout | 3.1.1 | 3 | astra-w20 | med | M | RetainedRows2752.md §2 and Uniform2752MarkedExits.lean |
| 3.1.1.5.1 | Check the ordered set omits 4 and ends at the retained maximum 29 (direct computation) | 3.1.1.5 | 3 | astra-w20 | low | S | RetainedRows2752.md §2 and Uniform2752MarkedExits.lean |
| 3.1.1.5.2 | Recompute preceding 5 as 3 and all other predecessors by finite supremum (direct computation) | 3.1.1.5 | 3 | astra-w20 | med | S | RetainedRows2752.md §2 and Uniform2752MarkedExits.lean |
| 3.1.1.5.3 | Compare the physical atPeak test to accepts with that predecessor including the e=1 exception (direct computation) | 3.1.1.5 | 3 | astra-w20 | med | S | RetainedRows2752.md §2 and Uniform2752MarkedExits.lean |
| 3.1.1.5.4 | Use the eight-endpoint partition in both the cover and directed evaluation | 3.1.1.5 | 3 | astra-w20 | med | S | Uniform2752MarkedPartition.lean |
| 3.1.1.5.4.1 | Use Uniform2752MarkedPartition.partition with sweep true and extra false | 3.1.1.5.4 | 6 | astra-w20 | low | S | Uniform2752MarkedPartition.lean |
| 3.1.1.5.4.2 | Compare the accepted paths with the two cap filters at the same eight prices (direct computation) | 3.1.1.5.4 | 3 | astra-w20 | med | S | Uniform2752MarkedPartition.lean |
| 3.1.2 | Price sweep histories using singleton and late forest bounds | 3.1 | 4 | astra-w20 | med | M | RetainedContact2752.md §10 |
| 3.1.2.1 | Specialize chronological transport in 3.3.3 with no compulsory label or first restrictions | 3.1.2 | 4 | astra-w20 | med | M | RetainedContact2752.md §10 |
| 3.1.2.1.1 | Fix h by encode and y by arrivalCode on the physical draw (direct computation) | 3.1.2.1 | 4 | astra-w20 | low | S | RetainedContact2752.md §10 |
| 3.1.2.1.2 | Verify validProfile by the count balance and per-turn support (direct computation) | 3.1.2.1 | 4 | astra-w20 | low | S | RetainedContact2752.md §10 |
| 3.1.2.1.3 | Compute the starting mass by fixing exactly the initial set of labels (direct computation) | 3.1.2.1 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.2.1.4 | For each fixed target sum over distinct labelled assignments into arrival slots (direct computation) | 3.1.2.1 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.2.1.5 | Count padding permutations and cancel the extra factorial (direct computation) | 3.1.2.1 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.2.1.6 | Compute direction fees with the actual four-bit masks (direct computation) | 3.1.2.1 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.2.1.7 | Compare the resulting history product to startMass times terminal g times eleven Words.entry factors (direct computation) | 3.1.2.1 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.2.1.8 | Sum profile contributions and then sum accepted histories with no conditioning (direct computation) | 3.1.2.1 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.2.2 | Bound all additional arrivals by the largest applicable numerator P in the block (direct computation) | 3.1.2 | 4 | astra-w20 | low | S | RetainedContact2752.md §10 |
| 3.1.2.3 | Evaluate the depth-eight demand by iterating the open-cell cap and deducting two at 35 (direct computation) | 3.1.2 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.2.4 | Check the D and O indicators and the three weight-128 singletons (direct computation) | 3.1.2 | 4 | astra-w20 | low | S | RetainedContact2752.md §10 |
| 3.1.2.5 | With no singleton check Z ≥ demand and hence the dth power dominates one (direct computation) | 3.1.2 | 4 | astra-w20 | low | S | RetainedContact2752.md §10 |
| 3.1.2.6 | Enumerate ordered tuples for d=4 through q=51, d=3 through 60 and d=2 thereafter (direct computation) | 3.1.2 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.2.7 | For each prescribed distinct subset check the cleared mixed-moment inequality of RetainedContact §10 (direct computation) | 3.1.2 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.2.8 | Check the constant-one alternative has empty outgoing set (direct computation) | 3.1.2 | 4 | astra-w20 | low | S | RetainedContact2752.md §10 |
| 3.1.2.9 | Enumerate the complete late forest and guard without first increments (direct computation) | 3.1.2 | 4 | astra-w20 | med | S | RetainedContact2752.md §10 |
| 3.1.3 | Compute the eight disjoint exit brackets at fixed endpoint prices | 3.1 | 4 | astra-w20 | med | M | RetainedRows2752.md §2 |
| 3.1.3.1 | Partition adjusted exits by 1,2,3,5,8,13,20,29 with block-zero width-16 adjustment two (direct computation) | 3.1.3 | 4 | astra-w20 | low | S | RetainedRows2752.md §2 |
| 3.1.3.2 | Enumerate common target profiles and sum supported arrival pairs before exponentiation (direct computation) | 3.1.3 | 4 | astra-w20 | low | S | RetainedRows2752.md §2 |
| 3.1.3.3 | Convolve binomial survivor counts at each entering and arriving count for 16 miss subsets (direct computation) | 3.1.3 | 4 | astra-w20 | low | S | RetainedRows2752.md §2 |
| 3.1.3.4 | Check every inclusive count equals the sum of exact counts over supersets (direct computation) | 3.1.3 | 4 | astra-w20 | low | S | RetainedRows2752.md §2 |
| 3.1.3.5 | Apply mask weights at 112 bits and check the cleared denominators and factorials (direct computation) | 3.1.3 | 4 | astra-w20 | low | S | RetainedRows2752.md §2 |
| 3.1.3.6 | Filter c+m−h at both limits with permanent caps on the last two blocks (direct computation) | 3.1.3 | 4 | astra-w20 | low | S | RetainedRows2752.md §2 |
| 3.1.3.7 | Verify terminal and backward floor and ceiling inequalities at 176 bits over eleven blocks (direct computation) | 3.1.3 | 4 | astra-w20 | low | S | RetainedRows2752.md §2 |
| 3.1.3.8 | Subtract predecessor lower from current upper at the same tariff with zero lower for endpoint one (direct computation) | 3.1.3 | 4 | astra-w20 | low | S | RetainedRows2752.md §2 |
| 3.1.3.9 | Compare the eight-bracket sum directly with the budget before adding the sweep spill (direct computation) | 3.1.3 | 3 | astra-w20 | med | S | RetainedRows2752.md §2 |
| 3.1.4 | Certify the 78 weighted sweepTicks inequalities including S(30,16) | 3.1 | 4 | astra-w20 | low | S | RetainedRows2752.md §4 |
| 3.1.4.1 | Sum initial weights choose(q,c)(u−1)^(q−c) over c and divide by 2^176 u^q (direct computation) | 3.1.4 | 4 | astra-w20 | low | S | RetainedRows2752.md §4 |
| 3.1.4.2 | Cross-multiply 23 width-16 targets including the narrow q=48 row (direct computation) | 3.1.4 | 4 | astra-w20 | low | S | RetainedRows2752.md §4 |
| 3.1.4.3 | Cross-multiply 27 width-32 targets including the narrow q=47 row (direct computation) | 3.1.4 | 4 | astra-w20 | low | S | RetainedRows2752.md §4 |
| 3.1.4.4 | Cross-multiply 28 width-64 targets (direct computation) | 3.1.4 | 4 | astra-w20 | low | S | RetainedRows2752.md §4 |
| 3.1.4.5 | Apply sweep_budget with lo=46 ≤ q and hi=q < edgeCut k | 3.1.4 | 5 | astra-w20 | low | S | w2-heavy-retained af03faba0 Uniform2752LargeSweepBudget.lean |
| 3.1.4.5.1 | Evaluate the live cutoff at widths 16, 32, 64 as 69, 73, 74 | 3.1.4.5 | 5 | astra-w20 | low | S | w2-heavy-retained af03faba0 Uniform2752LargeSweepBudget.lean |
| 3.1.4.5.2 | Check the rational sweepBound allowance and sweepCharge by finite row lookup | 3.1.4.5 | 5 | astra-w20 | low | S | w2-heavy-retained af03faba0 Uniform2752LargeSweepBudget.lean |
| 3.2 | firstRetained for 51 live rows q < 46 summing j < 26 with spillS | 3 | 4 | astra-w20 | med | M | RetainedH12752.md §3 |
| 3.2.1 | Restrict the shared contact estimate 3.3 to first dates and average over targets | 3.2 | 4 | astra-w20 | med | M | RetainedContact2752.md §§1–9 |
| 3.2.1.1 | Complement the physical thresholds as in 3.1.1 with caps 33,18,12,14 (direct computation) | 3.2.1 | 4 | astra-w20 | low | S | RetainedContact2752.md §§1–9 |
| 3.2.1.2 | Instantiate first-contact selection and head prices for j=0…25 in the shared argument | 3.2.1 | 4 | astra-w20 | med | M | w2-heavy-retained af03faba0 Uniform2752LargeFirstRow.lean |
| 3.2.1.2.1 | Supply 29 ≤ q and q ≤ 45 to FirstCover.first_row | 3.2.1.2 | 5 | astra-w20 | low | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstRow.lean |
| 3.2.1.2.2 | Supply valid by j < 26 < 36 for Tariff.quoted | 3.2.1.2 | 5 | astra-w20 | low | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstRow.lean |
| 3.2.1.2.3 | Instantiate Tariff.quoted.physical for the same supported e,j,b and firstPlan | 3.2.1.2 | 3 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstPositionCap.lean |
| 3.2.1.2.3.1 | Check the Wave.valid cap from the stored wave words for each load | 3.2.1.2.3 | 5 | astra-w20 | low | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstPositionCap.lean |
| 3.2.1.2.3.2 | Recover Wave.Cyclic.Book from the scan witnesses | 3.2.1.2.3 | 5 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstPositionCap.lean |
| 3.2.1.2.3.3 | Check the chosen tariff weight is positive | 3.2.1.2.3 | 5 | astra-w20 | low | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstPositionCap.lean |
| 3.2.1.2.3.4 | Check Words.complete for each coverage lookup with j < s < 36 (direct computation) | 3.2.1.2.3 | 3 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstPositionCap.lean |
| 3.2.1.2.3.5 | Supply covers_of_positions.cap at admissible t with the prescribed initial subset | 3.2.1.2.3 | 4 | astra-w20 | med | M | RetainedContact2752.md §§3–7 |
| 3.2.1.2.3.5.1 | Check S.card equals the initial center count (direct computation) | 3.2.1.2.3.5 | 4 | astra-w20 | low | S | RetainedContact2752.md §§3–7 |
| 3.2.1.2.3.5.2 | Enumerate zero through four outside labels and the corresponding shift vector (direct computation) | 3.2.1.2.3.5 | 4 | astra-w20 | med | S | RetainedContact2752.md §§3–7 |
| 3.2.1.2.3.5.3 | Apply the common contact estimate to positionMass at the chosen timeline | 3.2.1.2.3.5 | 4 | astra-w20 | med | S | RetainedContact2752.md §§3–7 |
| 3.2.1.2.3.5.3.1 | Compare the position event indicator with the paid sum on the fixed tape (direct computation) | 3.2.1.2.3.5.3 | 4 | astra-w20 | med | S | RetainedContact2752.md §§3–7 |
| 3.2.1.2.3.5.3.2 | Sum the paid weights over target profiles preserving original masks (direct computation) | 3.2.1.2.3.5.3 | 4 | astra-w20 | med | S | RetainedContact2752.md §§3–7 |
| 3.2.1.2.3.5.4 | Charge the terminal factor (terminalRate/2048)^n against available (direct computation) | 3.2.1.2.3.5 | 4 | astra-w20 | med | S | RetainedContact2752.md §§3–7 |
| 3.2.1.2.3.5.5 | Cancel the owner mass by scale_available after summing positions | 3.2.1.2.3.5 | 5 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstPositionCap.lean |
| 3.2.1.2.4 | Supply Tariff.quoted.budget by comparing directedCost with cap on each supported cell (direct computation) | 3.2.1.2 | 4 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstRow.lean |
| 3.2.1.2.5 | Recover Quoted by pairing value ≤ cost with directedCost ≤ cap for the same FirstRow | 3.2.1.2 | 5 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstRow.lean |
| 3.2.1.3 | Enumerate supported flags and compulsory entries for every early date | 3.2.1 | 4 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstTariff.lean |
| 3.2.1.3.1 | Evaluate the supported triple test by k and j | 3.2.1.3 | 5 | astra-w20 | low | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstTariff.lean |
| 3.2.1.3.2 | Verify turn support by arrival_empty before the first possible arrival | 3.2.1.3 | 5 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstTariff.lean |
| 3.2.1.3.3 | Check tape_feasible with no forced label | 3.2.1.3 | 5 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstTariff.lean |
| 3.2.1.3.4 | Check tape_feasible with the forced label in freshSet | 3.2.1.3 | 5 | astra-w20 | med | S | w2-heavy-retained af03faba0 Uniform2752LargeFirstTariff.lean |
| 3.2.1.4 | Apply the history bound of 3.3.3 and exact-mask sum of 3.3.4 at early dates | 3.2.1 | 4 | astra-w20 | med | M | RetainedContact2752.md §§1–9 |
| 3.2.1.4.1 | Partition the six near ages into unchanged, freed and compulsory cases (direct computation) | 3.2.1.4 | 4 | astra-w20 | med | S | RetainedContact2752.md §§1–9 |
| 3.2.1.4.2 | Charge D or O at each uncovered slot before j (direct computation) | 3.2.1.4 | 4 | astra-w20 | med | S | RetainedContact2752.md §§1–9 |
| 3.2.1.4.3 | Compare the minimal large union to the occupied cells via the private cells (direct computation) | 3.2.1.4 | 4 | astra-w20 | med | S | RetainedContact2752.md §§1–9 |
| 3.2.1.4.4 | Charge each still active small choice by its length divided by c−8d (direct computation) | 3.2.1.4 | 4 | astra-w20 | med | S | RetainedContact2752.md §§1–9 |
| 3.2.1.4.5 | Check front contributions at the initially truncated ages j < 6 (direct computation) | 3.2.1.4 | 4 | astra-w20 | med | S | RetainedContact2752.md §§1–9 |
| 3.2.1.4.6 | Sum the target multiplicity once per block preserving all front indices (direct computation) | 3.2.1.4 | 4 | astra-w20 | med | S | RetainedContact2752.md §§1–9 |
| 3.2.2 | Price all 51 original early rows including S(34,19) before multiplying by W | 3.2 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.2.1 | Compute the two flag passes preserving the front indices (direct computation) | 3.2.2 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.2.2 | Compute the one-change transition (VX, ZX+VY) and ordinary front term (direct computation) | 3.2.2 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.2.3 | Check both endpoint contractions at 200 bits with identical bracket tariffs (direct computation) | 3.2.2 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.2.4 | Cross-multiply firstOriginal against 51 weighted sums with spill included once (direct computation) | 3.2.2 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.2.5 | Use first_row.budget at the unchanged prices or the revised split price from 3.2.4 (direct computation) | 3.2.2 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.3 | Supply Recorded.Tables for the width 32 load 29 split shared with 3.3 | 3.2 | 3 | astra-w20 | med | M | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWireBounds.lean |
| 3.2.3.1 | Supply Tables.front for every endpoint and supported flag at j < 36 | 3.2.3 | 3 | astra-w20 | med | M | RetainedFrontSieve2752.md |
| 3.2.3.1.1 | Convert endpoint, j, b to recorded indices and check rowB_eq | 3.2.3.1 | 3 | astra-w20 | med | S | RetainedFrontSieve2752.md |
| 3.2.3.1.1.1 | Evaluate rowB_eq for 20 rates, three starting indices and seven coordinates | 3.2.3.1.1 | 5 | astra-w20 | low | S | opus-d1-front-sieve 3ebc95883 Uniform2752RetainedFrontBound.lean |
| 3.2.3.1.1.2 | Verify recorded firstRate membership in rates20 on the nontriple supported domain (direct computation) | 3.2.3.1.1 | 3 | astra-w20 | med | S | RetainedFrontSieve2752.md |
| 3.2.3.1.1.3 | Convert the nontriple first index to min (5−j) 2 (direct computation) | 3.2.3.1.1 | 3 | astra-w20 | low | S | RetainedFrontSieve2752.md |
| 3.2.3.1.2 | Compare upperRef at 5−j to all seven front entries on scale 2^224 | 3.2.3.1 | 3 | astra-w20 | med | S | RetainedFrontSieve2752.md |
| 3.2.3.1.2.1 | For supported triples check j ≥ 4 and pad the three closed-form entries by zeros (direct computation) | 3.2.3.1.2 | 3 | astra-w20 | low | S | RetainedFrontSieve2752.md |
| 3.2.3.1.2.2 | Compare nontriple rowL lookup with each stored front entry (direct computation) | 3.2.3.1.2 | 3 | astra-w20 | med | S | RetainedFrontSieve2752.md |
| 3.2.3.2 | Supply Tables.middle on the same domain for every j < s < 36 | 3.2.3 | 5 | astra-w20 | med | M | opus-e1-selection e9265d769 Uniform2752RetainedSelectionAll.lean |
| 3.2.3.2.1 | Selection.total checks both spots plus the empty column against fee | 3.2.3.2 | 5 | astra-w20 | med | S | opus-e1-selection e9265d769 Uniform2752RetainedSelectionAll.lean |
| 3.2.3.2.2 | Selection.direct checks the first spot against fee × alpha 0 | 3.2.3.2 | 5 | astra-w20 | low | S | opus-e1-selection e9265d769 Uniform2752RetainedSelectionAll.lean |
| 3.2.3.2.3 | Selection.other checks the next spot against fee × alpha 1 | 3.2.3.2 | 5 | astra-w20 | low | S | opus-e1-selection e9265d769 Uniform2752RetainedSelectionAll.lean |
| 3.2.3.2.4 | Selection.marked enumerates count vectors of total one through four against Later.units | 3.2.3.2 | 5 | astra-w20 | med | S | opus-e1-selection e9265d769 Uniform2752RetainedSelectionAll.lean |
| 3.2.3.2.5 | Check the eleven SelCheck polynomial tables at their exact coverages | 3.2.3.2 | 5 | astra-w20 | med | S | opus-e1-selection e9265d769 Uniform2752RetainedSelectionAll.lean |
| 3.2.3.2.6 | Check selection_of_rows at all nine endpoints with j < s < 36 | 3.2.3.2 | 5 | astra-w20 | med | S | opus-e1-selection e9265d769 Uniform2752RetainedSelectionAll.lean |
| 3.2.3.3 | Supply Tables.transport for each supported endpoint, date and flag | 3.2.3 | 3 | astra-w20 | med | M | opus-e1-transport 1b6c24256 Uniform2752RetainedTransportCheck.lean |
| 3.2.3.3.1 | TransportSpec.ordinary checks dates 6…45 with argument 7 and dated/32 | 3.2.3.3 | 5 | astra-w20 | med | S | opus-e1-transport 1b6c24256 Uniform2752RetainedTransportCheck.lean |
| 3.2.3.3.2 | TransportSpec.arrival checks dates 6…43 for four indices with argument 2i+1 and arrive/32 | 3.2.3.3 | 5 | astra-w20 | med | S | opus-e1-transport 1b6c24256 Uniform2752RetainedTransportCheck.lean |
| 3.2.3.3.3 | TransportSpec.guard checks both flags at 44 with arguments 7 and 3 | 3.2.3.3 | 5 | astra-w20 | med | S | opus-e1-transport 1b6c24256 Uniform2752RetainedTransportCheck.lean |
| 3.2.3.3.4 | Evaluate triplesOk at the nine endpoints over List.range 36 | 3.2.3.3 | 5 | astra-w20 | med | S | opus-e1-transport 1b6c24256 Uniform2752RetainedTransportCheck.lean |
| 3.2.3.3.5 | Apply spec_of_triples at each supported flag | 3.2.3.3 | 5 | astra-w20 | med | S | opus-e1-transport 1b6c24256 Uniform2752RetainedTransportCheck.lean |
| 3.2.3.3.6 | Dispatch on e and convert j < 36 to list membership to supply Tables.transport (direct computation) | 3.2.3.3 | 3 | astra-w20 | low | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.2.3.4 | Combine words_complete with Concrete.physical_of_tables for early_of_tables | 3.2.3 | 5 | astra-w20 | low | S | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWireBounds.lean |
| 3.2.3.4.1 | Evaluate threshold_dates by coverage lookup for each s < 36 | 3.2.3.4 | 5 | astra-w20 | low | S | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWords.lean |
| 3.2.3.4.2 | Evaluate Words.complete at 206,207,208,209,211,214,217,220,224,225,227 | 3.2.3.4 | 5 | astra-w20 | low | S | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWords.lean |
| 3.2.3.4.3 | Instantiate concrete_funding with he, hj, hb and the tests in 3.2.3.1–3 | 3.2.3.4 | 5 | astra-w20 | med | S | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWireBounds.lean |
| 3.2.3.4.4 | Apply histories_of_funding at the recorded first rate and Q29 wave | 3.2.3.4 | 5 | astra-w20 | med | S | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWireBounds.lean |
| 3.2.3.4.5 | Specialize physical_of_priced to width 32 with j < 36 | 3.2.3.4 | 5 | astra-w20 | med | S | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWireBounds.lean |
| 3.2.3.5 | Combine words_complete with Concrete.physical_of_tables for middle_of_tables | 3.2.3 | 5 | astra-w20 | low | S | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWireBounds.lean |
| 3.2.3.5.1 | Extract j < 36 from membership in Ico 26 36 | 3.2.3.5 | 5 | astra-w20 | low | S | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWireBounds.lean |
| 3.2.3.5.2 | Reuse the five shared inputs in 3.2.3.4 at the middle quote indices | 3.2.3.5 | 5 | astra-w20 | med | S | w11-physical-supplier 2c1b0c3c0 Uniform2752RetainedWireBounds.lean |
| 3.2.3.6 | Supply the clipped numerical budget used by both recorded quotes | 3.2.3 | 5 | astra-w20 | med | M | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.1 | Check Wave.valid29 at cap29 | 3.2.3.6 | 5 | astra-w20 | low | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.2 | Evaluate Q29.scans_ok and apply Wave.Cyclic.witnessed | 3.2.3.6 | 5 | astra-w20 | low | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.3 | Check TK.weight = 2^80 is positive | 3.2.3.6 | 5 | astra-w20 | low | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.4 | Compare all 64 joint rank profiles to the signature alphabets | 3.2.3.6 | 5 | astra-w20 | med | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.5 | Check the 2697 adaptive law rows with their clipped prefix widths | 3.2.3.6 | 5 | astra-w20 | med | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.6 | Evaluate terminal guard counts and directed block prices | 3.2.3.6 | 5 | astra-w20 | med | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.7 | Check shared exponents and packed convolution bounds | 3.2.3.6 | 5 | astra-w20 | med | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.8 | Compare all eleven updates to the directed cost on reachable counts | 3.2.3.6 | 5 | astra-w20 | med | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.9 | Check the 1224 lower and upper tariff equalities over 612 cases | 3.2.3.6 | 5 | astra-w20 | med | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.10 | Verify predecessor and signed budget at each supported index | 3.2.3.6 | 5 | astra-w20 | med | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.11 | Check budget j = Compact.early when j < 26 | 3.2.3.6 | 5 | astra-w20 | low | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.3.6.12 | Check budget j = Compact.middle when 26 ≤ j < 36 | 3.2.3.6 | 5 | astra-w20 | low | S | w11-retained-repair b24ab5a60 RetainedBackward2752.md |
| 3.2.4 | Pass from firstOriginal to firstPrice by saving 1518252 ticks in the split cell | 3.2 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.4.1 | Match all brackets except (3,5] term for term in the early quote (direct computation) | 3.2.4 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.4.2 | Check old early (3,5] lower ≥ 4852425043877 millionths (direct computation) | 3.2.4 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.4.3 | Check new early (3,4] upper ≤ 2676529055882 millionths (direct computation) | 3.2.4 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.4.4 | Check new early (4,5] upper ≤ 657643661256 millionths (direct computation) | 3.2.4 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.2.4.5 | Subtract floor of the saving from 48351916 to get 46833664 (direct computation) | 3.2.4 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.3 | middleRetained via FirstSource.middle on j ∈ [26,36) for 51 live rows without spill | 3 | 5 | astra-w20 | med | L | astra-w20-heavy aa5d12e5a HeavyFirstMiddle2752.lean |
| 3.3.1 | Select the physical first deep date and its eligible timelines | 3.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstSource2752.lean |
| 3.3.1.1 | Infer 29 ≤ q ≤ 45 from live, i in range 98 and q < 46 | 3.3.1 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstDates2752.lean |
| 3.3.1.2 | date_partition places each allowed draw at its unique adjusted peak endpoint | 3.3.1 | 5 | astra-w20 | low | S | Uniform2752MarkedPartition.lean |
| 3.3.1.2.1 | Uniform2752MarkedPartition.date_partition with the extra endpoint iff k=1 and q=29 | 3.3.1.2 | 6 | astra-w20 | low | S | Uniform2752MarkedPartition.lean |
| 3.3.1.3 | Project regularity from deepAt for gate | 3.3.1 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstSource2752.lean |
| 3.3.1.4 | Recover Paid.prior for all earlier dates | 3.3.1 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstSource2752.lean |
| 3.3.1.5 | Recover Meeting.blocked at the selected date | 3.3.1 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstSource2752.lean |
| 3.3.1.6 | Select a canonical enumerated large arc family by flag | 3.3.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyFirstDemand2752.lean |
| 3.3.1.6.1 | Recover the finite subset of arcs by converting the enumerated list to a set | 3.3.1.6 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyFirstDemand2752.lean |
| 3.3.1.6.2 | Compare the ordered list of this set to the input by canonical order | 3.3.1.6 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyFirstDemand2752.lean |
| 3.3.1.6.3 | Filter the powerset image by enumeration and the triple membership bit | 3.3.1.6 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstDemand2752.lean |
| 3.3.1.7 | Verify demand and length for supported first choices | 3.3.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyFirstLength2752.lean |
| 3.3.1.7.1 | For length ≤ 5 and gaps ≤ 144 substitute windowDemand directly | 3.3.1.7 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstDemand2752.lean |
| 3.3.1.7.2 | Otherwise compare the h=2 residual with the supremum over 2…6 then subtract 4 eta | 3.3.1.7 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstDemand2752.lean |
| 3.3.1.7.3 | If 8 fuel < c take fuel+1 and simplify the length inequality | 3.3.1.7 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstLength2752.lean |
| 3.3.1.7.4 | Check zero fuel and every extension preserves i=0 or 8(i−1)<c | 3.3.1.7 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstLength2752.lean |
| 3.3.1.7.5 | Uniform2752LargeFirstRoute.deep_route gives a paying arc list at live load and j < 36 | 3.3.1.7 | 6 | astra-w20 | low | S | Uniform2752LargeFirstRoute.lean |
| 3.3.1.8 | Average the pointwise inequality over assignments and targets and sum marked flags | 3.3.1 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstDates2752.lean |
| 3.3.1.8.1 | Expand public_sum on a singleton to check nonnegativity of each route | 3.3.1.8 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstDates2752.lean |
| 3.3.1.8.2 | Select the paying summand in the sum over its flag and then the sum over flags | 3.3.1.8 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstDates2752.lean |
| 3.3.1.8.3 | Check support inequality 7−k ≤ j+2 for every middle date | 3.3.1.8 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstDates2752.lean |
| 3.3.1.8.4 | Swap the two finite averages with the two-flag sum term by term | 3.3.1.8 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFirstDates2752.lean |
| 3.3.1.9 | Restrict PositionBounds to chosen timelines satisfying every block test ≤ e | 3.3.1 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotBracket2752.md |
| 3.3.2 | Supply RequiredBooks on each supported timeline and endpoint | 3.3 | 3 | astra-w20 | high | L | HeavyBookAssembly2752.md |
| 3.3.2.1 | Construct Provider from liveSet for every initial subset, core, shift vector and N < 5 | 3.3.2 | 3 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavySlotCohort2752.lean |
| 3.3.2.1.1 | Enumerate initial labels of the entering cardinality at flag zero (direct computation) | 3.3.2.1 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotCohort2752.lean |
| 3.3.2.1.2 | Restrict references to the supplied subset B of liveSet (direct computation) | 3.3.2.1 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotCohort2752.lean |
| 3.3.2.1.3 | Split basic cohorts at tag zero (direct computation) | 3.3.2.1 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotCohort2752.lean |
| 3.3.2.1.4 | Split positive near cohorts with no join (direct computation) | 3.3.2.1 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotCohort2752.lean |
| 3.3.2.1.5 | Track the named singleton in forced cohorts (direct computation) | 3.3.2.1 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotCohort2752.lean |
| 3.3.2.1.6 | Track the first one in waived cohorts (direct computation) | 3.3.2.1 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotCohort2752.lean |
| 3.3.2.1.7 | Select rep only when the Paid.rows fibre T is nonempty (direct computation) | 3.3.2.1 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotCohort2752.lean |
| 3.3.2.2 | Construct Offer on that representative with one common finite book | 3.3.2 | 3 | astra-w20 | high | L | HeavyBookAssembly2752.md |
| 3.3.2.2.1 | Enumerate X by disjoint first, ordinary, arrival and guard roles with decidable equality | 3.3.2.2 | 3 | astra-w20 | high | M | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.2.1.1 | Share large indices by xs and ordinal and index small picks by the full choice and ordinal (direct computation) | 3.3.2.2.1 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.2.1.2 | Deduplicate ordinary direct, outer and marker sites by the full site value | 3.3.2.2.1 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.1.2.1 | Compare ordinary indices by equality of full Site values including the role (direct computation) | 3.3.2.2.1.2 | 3 | astra-w20 | low | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.1.2.2 | Verify that distinct first, guard and arrival tags cannot be ordinary (direct computation) | 3.3.2.2.1.2 | 3 | astra-w20 | low | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.1.2.3 | Check port and coefficient consistency when two marker keys give one ordinary site | 3.3.2.2.1.2 | 3 | astra-w20 | med | M | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.1.2.3.1 | Test equality of frame pins at equal role and age for distinct keys (direct computation) | 3.3.2.2.1.2.3 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.1.2.3.2 | Compare coefficient assignments on equal marker images (direct computation) | 3.3.2.2.1.2.3 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.1.3 | Enumerate arrivals by block and sorted position and guards by ordinal (direct computation) | 3.3.2.2.1 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.2.1.4 | Bound non-first indices by 3151 and first indices by 46 times the choice count given length ≤ q+1 (direct computation) | 3.3.2.2.1 | 3 | astra-w20 | low | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.2.2 | Define W and its root choices on that enumeration | 3.3.2.2 | 3 | astra-w20 | high | M | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.2.2.1 | Set Layout.atSite and first by case analysis on the finite sum (direct computation) | 3.3.2.2.2 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.2.2 | Evaluate markers and coeff on the corresponding images (direct computation) | 3.3.2.2.2 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.2.3 | Check coeff0 including subsets outside the marker family (direct computation) | 3.3.2.2.2 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.2.4 | Check donor0 on every index (direct computation) | 3.3.2.2.2 | 3 | astra-w20 | med | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.2.2.5 | Check Book.nn from physicalEdge nonnegativity | 3.3.2.2.2 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadPhysical2752.lean |
| 3.3.2.2.2.6 | Check Book.pos from the two height formulas (direct computation) | 3.3.2.2.2 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.2.3 | Instantiate Inputs I and Consts K at the supported date and flag (direct computation) | 3.3.2.2 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteMenu2752.lean |
| 3.3.2.2.4 | Instantiate Ledger.Vectors indexed by I.j and deductions D on X (direct computation) | 3.3.2.2 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteMenu2752.lean |
| 3.3.2.2.5 | Check W.layout.first.val = j (direct computation) | 3.3.2.2 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySiteMenu2752.lean |
| 3.3.2.2.6 | Check W.cells = c on all lists by the demand definition (direct computation) | 3.3.2.2 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteMenu2752.lean |
| 3.3.2.2.7 | Check first height equals WordTariff.mass v tag (direct computation) | 3.3.2.2 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteMenu2752.lean |
| 3.3.2.2.8 | Check all line heights equal Paid.unitRate at the corresponding dates (direct computation) | 3.3.2.2 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteMenu2752.lean |
| 3.3.2.3 | Supply Facts for each compatible reference family on the same W | 3.3.2 | 3 | astra-w20 | high | M | HeavyBookAssembly2752.md |
| 3.3.2.3.1 | early follows from j < 36 | 3.3.2.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.2 | mode follows from the Modes premise of Offer | 3.3.2.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.3 | Check own by role ownership (direct computation) | 3.3.2.3 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.4 | Show listed covers every live first choice and its small companions | 3.3.2.3 | 3 | astra-w20 | med | M | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.3.4.1 | Compute choices as the image of key on T (direct computation) | 3.3.2.3.4 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.3.4.2 | Check each listed occurrence by its own image witness (direct computation) | 3.3.2.3.4 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.3.5 | Check lists.Enumerated for every choice (direct computation) | 3.3.2.3 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.6 | Check lists.inside for each small member (direct computation) | 3.3.2.3 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.7 | Restrict lists to triples when I.triple is true (direct computation) | 3.3.2.3 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.8 | positive follows from q ≥ 29 | 3.3.2.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.9 | Check load_eq by substituting q (direct computation) | 3.3.2.3 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.10 | Check edge equals physicalEdge for every ordered pair of sites (direct computation) | 3.3.2.3 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.11 | Check width equals Event.width k (direct computation) | 3.3.2.3 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.12 | Inherit tests from the chosen timeline in 3.3.1.9 | 3.3.2.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotFacts2752.lean |
| 3.3.2.3.13 | Supply menus by Coverage on every retained line slot | 3.3.2.3 | 3 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavySiteCoverage2752.lean |
| 3.3.2.3.13.1 | Check Singletons for direct and other sites | 3.3.2.3.13 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteVisits2752.lean |
| 3.3.2.3.13.1.1 | Test direct role, siteD and unit coefficient when the width test holds at t (direct computation) | 3.3.2.3.13.1 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteVisits2752.lean |
| 3.3.2.3.13.1.2 | Test outer role, siteO and unit coefficient when the width test holds at t+1 (direct computation) | 3.3.2.3.13.1 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteVisits2752.lean |
| 3.3.2.3.13.2 | Check PolynomialSites.outer and GridSites on the chosen keys (direct computation) | 3.3.2.3.13 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteCoverage2752.lean |
| 3.3.2.3.13.3 | Check Wave.valid, cyclic book and coverage lookup (direct computation) | 3.3.2.3.13 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteCoverage2752.lean |
| 3.3.2.3.13.4 | Check positive weight and Words.complete (direct computation) | 3.3.2.3.13 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteCoverage2752.lean |
| 3.3.2.3.13.5 | Compare marker family and coefficients to the polynomial by shape (direct computation) | 3.3.2.3.13 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteCoverage2752.lean |
| 3.3.2.3.13.6 | Enumerate LateSites frame, bit and names from 36 onward (direct computation) | 3.3.2.3.13 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteCoverage2752.lean |
| 3.3.2.3.14 | For grid at 35 exclude both removed keys at age seven (direct computation) | 3.3.2.3 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.3.15 | For late at 43 check LastBook in the outer frame with complemented direction (direct computation) | 3.3.2.3 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.3.16 | Check unique by recovering each ordinary index from its role and site | 3.3.2.3 | 3 | astra-w20 | med | M | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.3.16.1 | Exclude first by the root test and sinks by absence of a root (direct computation) | 3.3.2.3.16 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.3.16.2 | Compare ordinary indices by finite set subtype equality (direct computation) | 3.3.2.3.16 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.3.17 | Supply ranks via Representative for each eligible subset and choice | 3.3.2.3 | 3 | astra-w20 | high | M | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.3.17.1 | Enumerate the Pick equivalence with the choice footprint (direct computation) | 3.3.2.3.17 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotRepresentative2752.lean |
| 3.3.2.3.17.2 | Build frontRank from ordered positions and deductions | 3.3.2.3.17 | 3 | astra-w20 | med | M | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.3.17.2.1 | Rank first picks by date breaking ties by enumeration index (direct computation) | 3.3.2.3.17.2 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.3.17.2.2 | Check D on each first site equals the resulting rank value (direct computation) | 3.3.2.3.17.2 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.3.17.2.3 | Compare all ordered rank pairs for nondecreasing role dates (direct computation) | 3.3.2.3.17.2 | 3 | astra-w20 | low | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.3.17.3 | Check other deductions vanish outside the footprint on A (direct computation) | 3.3.2.3.17 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotRepresentative2752.lean |
| 3.3.2.3.17.4 | Check zero deduction on guard sinks (direct computation) | 3.3.2.3.17 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotRepresentative2752.lean |
| 3.3.2.3.17.5 | Check ded equals entering count plus local arrival rank (direct computation) | 3.3.2.3.17 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotRepresentative2752.lean |
| 3.3.2.3.17.6 | Check guards have guard role (direct computation) | 3.3.2.3.17 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotRepresentative2752.lean |
| 3.3.2.3.17.7 | Match arrivals to sorted turns through inverse numbering | 3.3.2.3.17 | 3 | astra-w20 | high | M | astra-w20-heavy aa5d12e5a HeavySlotChronology2752.md |
| 3.3.2.3.17.7.1 | Compute turn of each inverse-numbered position (direct computation) | 3.3.2.3.17.7 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotChronology2752.md |
| 3.3.2.3.17.7.2 | Compare assigned dates with these turns including equal-date ties (direct computation) | 3.3.2.3.17.7 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotChronology2752.md |
| 3.3.2.3.17.8 | Check align by adding the prescribed shift to target site 44 (direct computation) | 3.3.2.3.17 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotRepresentative2752.lean |
| 3.3.2.3.17.9 | Match roles at pickAge (direct computation) | 3.3.2.3.17 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotRepresentative2752.lean |
| 3.3.2.3.17.10 | Check firstFrame at coordinate 1024+coordX (direct computation) | 3.3.2.3.17 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotRepresentative2752.lean |
| 3.3.2.4 | Construct Rates on W with the same representative and end flag | 3.3.2 | 3 | astra-w20 | high | L | HeavyBookAssembly2752.md |
| 3.3.2.4.1 | Choose d and verify hd by nonnegativity of the first fee | 3.3.2.4 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadPhysical2752.lean |
| 3.3.2.4.2 | Check pos for the actual constants and inputs | 3.3.2.4 | 3 | astra-w20 | med | S | Uniform2752InteriorBandBasicRate.lean |
| 3.3.2.4.2.1 | Positive.u checks 2 ≤ I.u (direct computation) | 3.3.2.4.2 | 3 | astra-w20 | low | S | Uniform2752InteriorBandBasicRate.lean |
| 3.3.2.4.2.2 | Positive.q checks 0 < I.q (direct computation) | 3.3.2.4.2 | 3 | astra-w20 | low | S | Uniform2752InteriorBandBasicRate.lean |
| 3.3.2.4.2.3 | Positive.scale checks K.u > 0 (direct computation) | 3.3.2.4.2 | 3 | astra-w20 | low | S | Uniform2752InteriorBandBasicRate.lean |
| 3.3.2.4.2.4 | Positive.alpha checks K.alpha > 0 (direct computation) | 3.3.2.4.2 | 3 | astra-w20 | low | S | Uniform2752InteriorBandBasicRate.lean |
| 3.3.2.4.2.5 | Positive.direct checks all twenty direct denominators (direct computation) | 3.3.2.4.2 | 3 | astra-w20 | low | S | Uniform2752InteriorBandBasicRate.lean |
| 3.3.2.4.3 | Check live by 1024 < u × 2^date on every included site (direct computation) | 3.3.2.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.4 | Check direct uses Frame.allowances at the same triple flag (direct computation) | 3.3.2.4 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.5 | Verify cert for each transport table index | 3.3.2.4 | 3 | astra-w20 | med | S | Uniform2752InteriorBandTransport.lean |
| 3.3.2.4.5.1 | For both guards find a dominating joint row for every residue and zRow (direct computation) | 3.3.2.4.5 | 3 | astra-w20 | med | S | Uniform2752InteriorBandTransport.lean |
| 3.3.2.4.5.2 | Test dominates on lagRowsFast at lags 14 through 19 (direct computation) | 3.3.2.4.5 | 3 | astra-w20 | med | S | Uniform2752InteriorBandTransport.lean |
| 3.3.2.4.6 | Recover mask from Meeting.actual on the representative (direct computation) | 3.3.2.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.7 | Supply selects for every later root on the line | 3.3.2.4 | 3 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavySiteRetained2752.lean |
| 3.3.2.4.7.1 | Check nd on the list of retained dates (direct computation) | 3.3.2.4.7 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySiteRetained2752.lean |
| 3.3.2.4.7.2 | Check skip excludes first (direct computation) | 3.3.2.4.7 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySiteRetained2752.lean |
| 3.3.2.4.7.3 | Check start equals I.j (direct computation) | 3.3.2.4.7 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySiteRetained2752.lean |
| 3.3.2.4.7.4 | Check physical by the site role and target path | 3.3.2.4.7 | 3 | astra-w20 | med | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.7.4.1 | Compare direct and outer points with Target.Realizes by the two direction cases (direct computation) | 3.3.2.4.7.4 | 3 | astra-w20 | low | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.7.4.2 | Check the reflected first pin at offset 2^(i+1)−z and unreflected pin at z (direct computation) | 3.3.2.4.7.4 | 3 | astra-w20 | low | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.7.4.3 | Check the six guard shifts lie between 512 and 1537 (direct computation) | 3.3.2.4.7.4 | 3 | astra-w20 | low | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.7.4.4 | Substitute otherPar at the inverse-numbered arrival turn (direct computation) | 3.3.2.4.7.4 | 3 | astra-w20 | low | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.7.4.5 | Compare marker point with the full origin residue (direct computation) | 3.3.2.4.7.4 | 3 | astra-w20 | low | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.7.5 | Check mask zeroes donors away from their own root (direct computation) | 3.3.2.4.7 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteRetained2752.lean |
| 3.3.2.4.7.6 | Check edge against connection.delta | 3.3.2.4.7 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadPhysical2752.lean |
| 3.3.2.4.7.7 | Enumerate ports injectively before date 36 (direct computation) | 3.3.2.4.7 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.4.7.8 | Check Represents at the target for each named port (direct computation) | 3.3.2.4.7 | 3 | astra-w20 | med | S | HeavyOrdinaryPins2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.3.2.4.7.9 | Compare each donor against its vector slot (direct computation) | 3.3.2.4.7 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteRetained2752.lean |
| 3.3.2.4.8 | Check deduct against q using only supported ranks (direct computation) | 3.3.2.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.9 | Check fee × 2048 against Ledger.first for guard and other sites | 3.3.2.4 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadPhysical2752.lean |
| 3.3.2.4.10 | Supply buy via Purchase.Covered for each later root | 3.3.2.4 | 3 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavySiteAcquire2752.md |
| 3.3.2.4.10.1 | Check D and O singleton purchases (direct computation) | 3.3.2.4.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteAcquire2752.md |
| 3.3.2.4.10.2 | Evaluate polynomial purchases by distinct site shape (direct computation) | 3.3.2.4.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteAcquire2752.md |
| 3.3.2.4.10.3 | Evaluate late forest purchases on the remaining depths (direct computation) | 3.3.2.4.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteAcquire2752.md |
| 3.3.2.4.11 | Supply heads via jointHeads for the first root | 3.3.2.4 | 3 | astra-w20 | high | M | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.11.1 | Supply Lot by matching every choice to its footprint | 3.3.2.4.11 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.1.1 | Check Fits.enum on the large list (direct computation) | 3.3.2.4.11.1 | 3 | astra-w20 | low | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.1.2 | Check Fits.inside_all on the small list (direct computation) | 3.3.2.4.11.1 | 3 | astra-w20 | low | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.1.3 | Match Fits.roles to pickAge (direct computation) | 3.3.2.4.11.1 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.1.4 | Compare Fits.frames with the representative target pins (direct computation) | 3.3.2.4.11.1 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.1.5 | Check Fits.left by inclusion of the large tag in J (direct computation) | 3.3.2.4.11.1 | 3 | astra-w20 | low | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.1.6 | Check Fits.right by disjointness of the small tag from J (direct computation) | 3.3.2.4.11.1 | 3 | astra-w20 | low | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.1.7 | Read Fits.arc by the large list ordinal (direct computation) | 3.3.2.4.11.1 | 3 | astra-w20 | low | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.1.8 | Concatenate ranks by the strict age separation at six (direct computation) | 3.3.2.4.11.1 | 3 | astra-w20 | low | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.2 | Check Uniform.fixed_eq for all choices (direct computation) | 3.3.2.4.11 | 3 | astra-w20 | med | S | HeavyCommonPicks2752.md · bramcohen/astra-w20-census `8e9eda969` |
| 3.3.2.4.11.3 | Check Uniform.length against the selected length (direct computation) | 3.3.2.4.11 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadPicks2752.md |
| 3.3.2.4.11.4 | Check Uniform.zero for empty gaps (direct computation) | 3.3.2.4.11 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadPicks2752.md |
| 3.3.2.4.11.5 | Check Three.supported on the triple list (direct computation) | 3.3.2.4.11 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadPicks2752.md |
| 3.3.2.4.11.6 | Check Three.empty for small companions (direct computation) | 3.3.2.4.11 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadPicks2752.md |
| 3.3.2.4.11.7 | Check Three.size for the footprint (direct computation) | 3.3.2.4.11 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadPicks2752.md |
| 3.3.2.4.11.8 | Check the triple head budget and Quoted for the same prices | 3.3.2.4.11 | 3 | astra-w20 | med | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.11.8.1 | Compare uncut Ledger.quote against R for the nine first ages (direct computation) | 3.3.2.4.11.8 | 3 | astra-w20 | med | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.11.8.2 | Compare the number of triple lists times Model.falling R 2048 3 to first height (direct computation) | 3.3.2.4.11.8 | 3 | astra-w20 | med | S | HeavyBookInstallation2752.md · bramcohen/astra-w20-census `3bcfaecec` |
| 3.3.2.4.11.9 | Build Bundle for the mixed first menu | 3.3.2.4.11 | 5 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavyHeadPickBundle2752.lean |
| 3.3.2.4.11.9.1 | Check set_eq by converting each canonical list to a set (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.2 | Check sub for the fixed indices in J (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.3 | Check coords recovers the selected arc set (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.4 | Check unique on the fixed indices (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.5 | Test minimal by removing each arc (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.6 | Check valid by containment in arcs (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.7 | Check showsSite in the chosen frame (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.8 | Check zero when there are no gaps (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.9 | Check common fixed part for all companion tuples (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.10 | Enumerate small by matching the complementary footprint to located markers | 3.3.2.4.11.9 | 3 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.10.1 | Enumerate companion indices after subtracting J (direct computation) | 3.3.2.4.11.9.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.10.2 | Check the two inverse equations of the companion equivalence (direct computation) | 3.3.2.4.11.9.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.10.3 | Evaluate Located for each companion age and coordinate (direct computation) | 3.3.2.4.11.9.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.9.11 | Check cover by recovering each pair from a selected set and tuple (direct computation) | 3.3.2.4.11.9 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadBatch2752.md |
| 3.3.2.4.11.10 | Supply Grid for the mixed family | 3.3.2.4.11 | 3 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavyHeadNumeric2752.lean |
| 3.3.2.4.11.10.1 | Check up against the ceiling (direct computation) | 3.3.2.4.11.10 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadNumeric2752.lean |
| 3.3.2.4.11.10.2 | Check Scale.premium is nonnegative (direct computation) | 3.3.2.4.11.10 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadNumeric2752.lean |
| 3.3.2.4.11.10.3 | Check Scale.live vanishes at zero gaps (direct computation) | 3.3.2.4.11.10 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadNumeric2752.lean |
| 3.3.2.4.11.10.4 | Check Scale.bound against falling numerator and demand product (direct computation) | 3.3.2.4.11.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadNumeric2752.lean |
| 3.3.2.4.11.10.5 | Check donors bound for each menu set (direct computation) | 3.3.2.4.11.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadNumeric2752.lean |
| 3.3.2.4.11.10.6 | Check nn for every reachable rate (direct computation) | 3.3.2.4.11.10 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyHeadNumeric2752.lean |
| 3.3.2.4.11.10.7 | Check pay for all picks and levels including saturation at seven (direct computation) | 3.3.2.4.11.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadNumeric2752.lean |
| 3.3.2.4.11.10.8 | Sum eraseBill across donor counts and compare cap to principal height (direct computation) | 3.3.2.4.11.10 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyHeadNumeric2752.lean |
| 3.3.2.4.12 | Enumerate R and the sink equivalence with guard and arrival summands (direct computation) | 3.3.2.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.13 | Check guard role for each left summand (direct computation) | 3.3.2.4 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.14 | Check cost against G with the end flag of the timeline (direct computation) | 3.3.2.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.15 | Check nn for G (direct computation) | 3.3.2.4 | 3 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.16 | Check caps against Ledger.Arrivals for each slot and arrival index (direct computation) | 3.3.2.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.17 | Check arrived dates in the named four-turn block (direct computation) | 3.3.2.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.2.4.18 | Check arrived deduction equals incoming plus rank (direct computation) | 3.3.2.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySiteInstall2752.md |
| 3.3.3 | Bound charges by installed rates and pass to the chronological history sum | 3.3 | 5 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavySlotCharge2752.md |
| 3.3.3.1 | Transfer representative sites through 44 and directions strictly before 44 | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotTransport2752.md |
| 3.3.3.1.1 | Compare path sites on the retained prefix including the shift anchor at 44 | 3.3.3.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotTransport2752.md |
| 3.3.3.1.2 | Compare direction bits on the half-open prefix ending at 44 | 3.3.3.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotTransport2752.md |
| 3.3.3.2 | Recover chronological records from ordered helper tapes injectively | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRecordRecovery2752.md |
| 3.3.3.2.1 | Recover helper ordinals from initial labels and ordered entry lists | 3.3.3.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRecordRecovery2752.md |
| 3.3.3.2.2 | Recover the settings and references by reading the forced singleton or empty set | 3.3.3.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRecordRecovery2752.md |
| 3.3.3.2.3 | Compare recovered histories componentwise to cancel the encoding | 3.3.3.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRecordRecovery2752.md |
| 3.3.3.3 | Sort the disjoint union of guards, arrivals and first positions with tie rules | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotOrder2752.md |
| 3.3.3.3.1 | Compute offsets for the three disjoint position classes | 3.3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotOrder2752.md |
| 3.3.3.3.2 | Check sorting by date and the prescribed order on ties | 3.3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotOrder2752.md |
| 3.3.3.3.3 | Compare the inverse permutation with the named first and sink positions | 3.3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotOrder2752.md |
| 3.3.3.4 | Verify adjacent visits by signed intervals including terminal tips | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLogIntervals2752.md |
| 3.3.3.4.1 | Compare signed interval endpoints on consecutive distinct dates | 3.3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLogIntervals2752.md |
| 3.3.3.4.2 | Check equal-date cases using the corrected Grid35 and LastBook tests | 3.3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLogIntervals2752.md |
| 3.3.3.4.3 | Check terminal visits separately at 44 and 45 | 3.3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLogIntervals2752.md |
| 3.3.3.5 | Install Ranked and Ground into physical_schedule | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotChronology2752.md |
| 3.3.3.5.1 | Read Ground from the target, occupant and arrival cases | 3.3.3.5 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotChronology2752.md |
| 3.3.3.5.2 | Read Ranked from the sorted union and local offsets | 3.3.3.5 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotChronology2752.md |
| 3.3.3.6 | Apply guard lag 9 and 10 and exit minima to the ledger contributions | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLogInstall2752.md |
| 3.3.3.6.1 | Compute guard contributions at lag nine | 3.3.3.6 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLogInstall2752.md |
| 3.3.3.6.2 | Compute guard contributions at lag ten and the older release case | 3.3.3.6 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLogInstall2752.md |
| 3.3.3.6.3 | Take the smaller admissible exit allowance at each boundary | 3.3.3.6 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLogInstall2752.md |
| 3.3.3.7 | Eliminate partial root matchings and the R sinks | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRootBound2752.md |
| 3.3.3.7.1 | Enumerate partial donor-to-sink matches with distinct donor labels | 3.3.3.7 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRootBound2752.md |
| 3.3.3.7.2 | Multiply the remaining root charges after summing over the allowed targets | 3.3.3.7 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRootBound2752.md |
| 3.3.3.8 | Combine common_charge with charge_offer to give Paid.Charged | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotCharge2752.md |
| 3.3.3.8.1 | Supply actual from rows_of_live with sub, live, refs and the trial witness | 3.3.3.8 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotCharge2752.md |
| 3.3.3.8.2 | Supply group by the four cohort cases of 3.3.2.1 | 3.3.3.8 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotCharge2752.md |
| 3.3.3.8.3 | Supply ready by evaluating Provider at this nonempty history fibre | 3.3.3.8 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotCharge2752.md |
| 3.3.3.9 | Apply column_of_tables with Refers, blocked and nonnegative column cost | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotProvider2752.lean |
| 3.3.3.9.1 | Evaluate Refers on every selected reference | 3.3.3.9 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotProvider2752.lean |
| 3.3.3.9.2 | Project blocked from gate | 3.3.3.9 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotProvider2752.lean |
| 3.3.3.9.3 | Multiply nonnegative frontUnit by (G/2048)^N | 3.3.3.9 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotProvider2752.lean |
| 3.3.3.10 | Combine basic_columns, waived_columns and forced_columns into NearArc.Costs | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotColumns2752.lean |
| 3.3.3.10.1 | Sum the basic subcolumns over the empty setting | 3.3.3.10 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotColumns2752.lean |
| 3.3.3.10.2 | Sum the waived subcolumns over the one free date | 3.3.3.10 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotColumns2752.lean |
| 3.3.3.10.3 | Sum the forced subcolumns over the named joins | 3.3.3.10 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotColumns2752.lean |
| 3.3.3.11 | Use Selected, Enumerated and Books in cost_from_books to supply PositionBounds | 3.3.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySlotColumns2752.lean |
| 3.3.3.11.1 | Unfold source.charge to obtain Selected by equality | 3.3.3.11 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotColumns2752.lean |
| 3.3.3.11.2 | Project Enumerated from the family filter | 3.3.3.11 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotColumns2752.lean |
| 3.3.3.11.3 | Instantiate Books at flag zero with the given initial cardinality | 3.3.3.11 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySlotColumns2752.lean |
| 3.3.4 | Sum histories using exact masks and average the target profiles | 3.3 | 5 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavyHistorySum2752.md |
| 3.3.4.1 | Project physical histories onto central blocks preserving missing turns | 3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyMeeting2752.md |
| 3.3.4.1.1 | Compute entering and departing counts on each boundary | 3.3.4.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyMeeting2752.md |
| 3.3.4.1.2 | Compare each of the four miss indicators before and after projection | 3.3.4.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyMeeting2752.md |
| 3.3.4.2 | Place the compulsory arrival inside m and remove its extra factorial cost | 3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyMarkerHistory2752.md |
| 3.3.4.2.1 | Identify the turn and ordinal occupied by the compulsory label | 3.3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyMarkerHistory2752.md |
| 3.3.4.2.2 | Count permutations of the remaining m−1 additional arrivals | 3.3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyMarkerHistory2752.md |
| 3.3.4.3 | Sum inclusive misses over the common target before exact inversion | 3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyReadMask2752.md |
| 3.3.4.3.1 | Sum common target weights over the miss subset constraints | 3.3.4.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyReadMask2752.md |
| 3.3.4.3.2 | Invert the 16 inclusive counts by descending subset size | 3.3.4.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyReadMask2752.md |
| 3.3.4.4 | Separate first-one and forced contributions over seven target bits | 3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyOwnerBits2752.md |
| 3.3.4.4.1 | Enumerate seven-bit profiles by first one including the all-zero case | 3.3.4.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyOwnerBits2752.md |
| 3.3.4.4.2 | Subdivide by forced identity with its actual entry position | 3.3.4.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyOwnerBits2752.md |
| 3.3.4.5 | Convolve a single changed block with ordinary blocks | 3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyDateTotals2752.md |
| 3.3.4.5.1 | Check the ordinary vector component equals VX | 3.3.4.5 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyDateTotals2752.md |
| 3.3.4.5.2 | Check the modified vector component equals ZX+VY | 3.3.4.5 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyDateTotals2752.md |
| 3.3.4.6 | Apply terminal guard before contracting the date bands | 3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyGuardFast2752.md |
| 3.3.4.6.1 | Apply the flag-dependent terminal lookup to each final state | 3.3.4.6 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyGuardFast2752.md |
| 3.3.4.6.2 | Compare the contracted coefficients by summing the intermediate state | 3.3.4.6 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyGuardFast2752.md |
| 3.3.4.7 | Identify the resulting envelope with compactTicks of install | 3.3.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyDateTotals2752.md |
| 3.3.4.7.1 | Substitute installed V and R into the original and extra endpoint tables | 3.3.4.7 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyDateTotals2752.md |
| 3.3.4.7.2 | Compare the compact and expanded sums over accepted dates termwise | 3.3.4.7 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyDateTotals2752.md |
| 3.3.5 | Supply Bounds on compactTicks including the shared 3.2.3 split for midPrice | 3.3 | 4 | astra-w20 | med | M | RetainedRows2752.md §3 |
| 3.3.5.1 | original compares all 51 unmodified totals to middleOriginal | 3.3.5 | 4 | astra-w20 | med | S | RetainedRows2752.md §3 |
| 3.3.5.1.1 | Apply triple and other guard increments (15,27),(3,63),(3,3),(0,3),(0,0) by distance (direct computation) | 3.3.5.1 | 4 | astra-w20 | med | S | RetainedRows2752.md §3 |
| 3.3.5.1.2 | Compute directed 200-bit contractions with increments on original flags (direct computation) | 3.3.5.1 | 4 | astra-w20 | med | S | RetainedRows2752.md §3 |
| 3.3.5.1.3 | Compare weighted totals without spill against the retained middle cells (direct computation) | 3.3.5.1 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.3.5.2 | other compares each unchanged bracket at width 32 load 29 (direct computation) | 3.3.5 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.3.5.3 | old5 checks the lower of 106434115835 millionths (direct computation) | 3.3.5 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.3.5.4 | new4 checks the upper of 62654442015 millionths (direct computation) | 3.3.5 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.3.5.5 | new5 checks the upper of 14320388608 millionths (direct computation) | 3.3.5 | 4 | astra-w20 | low | S | RetainedRows2752.md §3 |
| 3.3.5.6 | change_bound takes 29459 whole ticks from 1397158 to obtain 1367699 | 3.3.5 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyMiddleBook2752.lean |
| 3.4 | finalDate via RouteDigits.final_of_paired for 408 unrestricted date cells | 3 | 5 | astra-w20 | low | M | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.1 | Transport deepAt to a joint finite history with a loss bound | 3.4 | 5 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.1 | For 36…39 apply ordered outerDraw to the first eight labels and bound inside the average | 3.4.1 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.1.1 | Check j ≥ 36 rules out the residual branch j < 34 (direct computation) | 3.4.1.1 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.1.2 | Reindex the first eight ordered labels and fold the regional sum | 3.4.1.1 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.1.2.1 | Uniform2754ChainOrderedProofFourth.outerDraw for ordered m and date below 40 | 3.4.1.1.2 | 6 | astra-w20 | low | S | Uniform2754ChainOrderedProofFourth.lean |
| 3.4.1.1.2.2 | Uniform2754ChainOrderedProofCarrier40.regionBound for positive load and dates 36…39 | 3.4.1.1.2 | 6 | astra-w20 | low | S | Uniform2754ChainOrderedProofCarrier40.lean |
| 3.4.1.1.2.3 | Uniform2754ChainOrderedProofCohort40.folded for the selected labels | 3.4.1.1.2 | 6 | astra-w20 | low | S | Uniform2754ChainOrderedProofCohort40.lean |
| 3.4.1.2 | For 40…43 apply closeOuter to the whole event before regrouping the charge | 3.4.1 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.2.1 | Apply guardAt at fixed target and sum before splitting at degree eleven | 3.4.1.2 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.2.1.1 | Uniform2754ChainOrderedProofLastFour.closeOuter for dates at least 40 | 3.4.1.2.1 | 6 | astra-w20 | low | S | Uniform2754ChainOrderedProofLastFour.lean |
| 3.4.1.2.1.2 | Uniform2754ChainOrderedProofLastFour.guardAt for positive load and each target | 3.4.1.2.1 | 6 | astra-w20 | low | S | Uniform2754ChainOrderedProofLastFour.lean |
| 3.4.1.2.1.3 | Uniform2754ChainOrderedProofCohort44.bySize for the charge | 3.4.1.2.1 | 6 | astra-w20 | low | S | Uniform2754ChainOrderedProofCohort44.lean |
| 3.4.1.2.2 | Compare the regrouped bySize sum with the whole upper charge (direct computation) | 3.4.1.2 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.3 | Preserve restricted joint tariff legality and identify decoded center count | 3.4.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLossDual2752.md |
| 3.4.1.3.1 | Compare restricted and original fees on a surviving pattern | 3.4.1.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLossDual2752.md |
| 3.4.1.3.2 | Check zero completion by positivity and positive completion by decoded_C | 3.4.1.3 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLossDual2752.md |
| 3.4.1.4 | Propagate the allowance for every coherent frame and telescope at the root | 3.4.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLossDual2752.md |
| 3.4.1.4.1 | Check frame_step on a nonnegative continuation | 3.4.1.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLossDual2752.md |
| 3.4.1.4.2 | Sum the root coefficients after applying step_bound | 3.4.1.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLossDual2752.md |
| 3.4.1.5 | Bound discarded prefix weight using 1+4p before reset | 3.4.1 | 5 | astra-w20 | med | S | HeavyReview2752.md §H3 |
| 3.4.1.5.1 | Sum idle, direct and far moves with the nonvirgin rates (direct computation) | 3.4.1.5 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.5.2 | Sum ordered distinct pairs using n(n−1) and weight five (direct computation) | 3.4.1.5 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.5.3 | Sum thinnings to 2^k and check three mode totals (direct computation) | 3.4.1.5 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.5.4 | Bound keys by 256(n+1)^2 choose(23,9) with null padding (direct computation) | 3.4.1.5 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.5.5 | Charge each rounded edge before merging and leave the zero-loss case zero (direct computation) | 3.4.1.5 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.6 | Bound the loss over profiles by twice the weighted error | 3.4.1 | 5 | astra-w20 | med | S | HeavyReview2752.md §H3 |
| 3.4.1.6.1 | Enumerate the at most two compatible terminal profiles at a boundary (direct computation) | 3.4.1.6 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.1.6.2 | Enumerate the at most two compatible terminal profiles away from a boundary (direct computation) | 3.4.1.6 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.4.2 | Price history prefixes and closing moves with packed digits | 3.4 | 5 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavyRouteDigits2752.md |
| 3.4.2.1 | Encode the grouped rank alphabet in 315 runs | 3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRankColumn2752.md |
| 3.4.2.1.1 | Check alphabet and word count at t ≥ 32 against block eight | 3.4.2.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRankColumn2752.md |
| 3.4.2.1.2 | Intersect competitor masks for each subset and use packed ranks below 16 | 3.4.2.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRankColumn2752.md |
| 3.4.2.1.3 | Retain the original cost for larger masks and use rankOracleEq below date 32 | 3.4.2.1 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyRankColumn2752.md |
| 3.4.2.2 | Recover the joint census by indexed reads at the compatible profiles | 3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyTerminalIndex2752.md |
| 3.4.2.2.1 | Compare the joint key before and after sorted mask updates | 3.4.2.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyTerminalIndex2752.md |
| 3.4.2.2.2 | Sum indexed contributions including zero for absent keys | 3.4.2.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyTerminalIndex2752.md |
| 3.4.2.3 | Compute four premium profile factors and preserve both shifted center prices | 3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyProfileDigits2752.md |
| 3.4.2.3.1 | Evaluate high < 4 and mid < 2 on the reachable profile grid | 3.4.2.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyProfileDigits2752.md |
| 3.4.2.3.2 | Check digit growth by nine for four factors and by three thereafter | 3.4.2.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyProfileDigits2752.md |
| 3.4.2.3.3 | Check 3^49 < 2^96 and the factorial rescaling at each degree | 3.4.2.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyProfileDigits2752.md |
| 3.4.2.4 | Bound packed digit coefficients to prevent carries | 3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyPackedLanes2752.md |
| 3.4.2.4.1 | Compare both linear lane evaluations with the carried terminal | 3.4.2.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyPackedLanes2752.md |
| 3.4.2.4.2 | Clear the stop-40 denominator with powers of 32400 | 3.4.2.4 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyPackedLanes2752.md |
| 3.4.2.4.3 | Bound each stop-44 digit by 2^57 × 4096^i including unused positions | 3.4.2.4 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyPackedLanes2752.md |
| 3.4.2.5 | Match reversed triangular indices to the original polynomial coefficients | 3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyTriangle2752.md |
| 3.4.2.5.1 | Check d=24−6c−5r recovers all fifteen positions for c+r ≤ 4 | 3.4.2.5 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyTriangle2752.md |
| 3.4.2.5.2 | Check offsets five and six and zero continuations at total four | 3.4.2.5 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyTriangle2752.md |
| 3.4.2.5.3 | Extract positions 24 and 18 after reduction modulo the 25th radix power | 3.4.2.5 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyTriangle2752.md |
| 3.4.2.6 | Share checkpoints across even dates and preserve the selected cut | 3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavySharedDates2752.md |
| 3.4.2.6.1 | Check coincidence through layer 24 for all eight dates | 3.4.2.6 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySharedDates2752.md |
| 3.4.2.6.2 | Check coincidence through layer 28 for dates at least 38 | 3.4.2.6 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySharedDates2752.md |
| 3.4.2.6.3 | For each adjacent pair stop sharing before the even date rebate | 3.4.2.6 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavySharedDates2752.md |
| 3.4.2.7 | Pool Skip, Old and Join closing moves by destination | 3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyClosePool2752.md |
| 3.4.2.7.1 | Apply the cut before reset and record pending weight for dropped states | 3.4.2.7 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyClosePool2752.md |
| 3.4.2.7.2 | Compute Skip on all masks and Join and leave with the added bit | 3.4.2.7 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyClosePool2752.md |
| 3.4.2.7.3 | Compute Old by Marks.update retaining the k > 3 exception | 3.4.2.7 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyClosePool2752.md |
| 3.4.2.8 | Fuse the last two phases without an intermediate cut | 3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyFusedClose2752.md |
| 3.4.2.8.1 | Restrict fusion to phase two strictly before the final date | 3.4.2.8 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyFusedClose2752.md |
| 3.4.2.8.2 | Send all emitted edges directly to the closing pool with zero intermediate discard | 3.4.2.8 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyFusedClose2752.md |
| 3.4.2.9 | Sum penultimate marked splits with binomial multiplicity before componentwise ceilings | 3.4.2 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyPenultimate2752.md |
| 3.4.2.9.1 | Check multiplicity choose(k−a,i−h) on h ≤ i ≤ h+k−a and zero elsewhere | 3.4.2.9 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyPenultimate2752.md |
| 3.4.2.9.2 | Group next prices by i, check bit and destination center | 3.4.2.9 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyPenultimate2752.md |
| 3.4.2.9.3 | Round each of the three pooled components separately after applying the move coefficient | 3.4.2.9 | 5 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyPenultimate2752.md |
| 3.4.2.10 | Use result_eq for paired_eq and apply earlyTicks_bound through late_exact | 3.4.2 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.2.10.1 | Convert k,u,t to live indices and prove 0 < u+29 ≤ 45 and 36 ≤ t+36 < 44 | 3.4.2.10 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.2.10.2 | Substitute result_eq at those indices and cast the integer ceiling comparison | 3.4.2.10 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.3 | Supply L.valid via Packed.valid_bare | 3.4 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFortyTable2752.lean |
| 3.4.3.1 | Use same4 at depth nine to show nonnegative evaluate | 3.4.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFortyTable2752.lean |
| 3.4.3.1.1 | Alias29PinAllAccess.same4 at b=9 identifies evaluate with a natural cast | 3.4.3.1 | 6 | astra-w20 | low | S | Alias29PinAllAccess.lean |
| 3.4.3.2 | Check both integer-to-natural identities in bare.valid | 3.4.3 | 5 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a HeavyFortyTable2752.lean |
| 3.4.4 | Supply checks with one common cut per row for all eight pairedTicks caps | 3.4 | 3 | astra-w20 | med | M | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.4.1 | Select one cut for each of the 51 width and load pairs (direct computation) | 3.4.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.4.2 | Compute moments with shortRate, shortTop, W and the loss term (direct computation) | 3.4.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.4.3 | Sum nine group ceilings separately for each date (direct computation) | 3.4.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.4.4 | Compare all 204 cells at dates 36…39 with dateCap (direct computation) | 3.4.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.4.5 | Compare all 204 cells at dates 40…43 with dateCap (direct computation) | 3.4.4 | 3 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyEarlyFinal2752.lean |
| 3.4.4.6 | Sum installed caps to 114961936 with zero spare (direct computation) | 3.4.4 | 4 | astra-w20 | low | S | HeavyReview2752.md §H3 |
| 3.5 | Assemble the four estimates with heavy_of_retained | 3 | 6 | astra-w20 | low | S | Uniform2752LargeRetained.lean |
| 3.5.1 | sweep_unrestricted restores regular using the sweep charge and W_nonneg | 3.5 | 6 | astra-w20 | low | S | Uniform2752LargeRetained.lean |
| 3.5.2 | early_unrestricted restores the first sum using spillS and W_nonneg | 3.5 | 6 | astra-w20 | low | S | Uniform2752LargeRetained.lean |
| 3.5.3 | unrestricted restores middle mass using physical_counts and W_nonneg | 3.5 | 6 | astra-w20 | low | S | Uniform2752LargeRetained.lean |
| 3.5.4 | physical_direct uses the middle residual and last_direct for finalDate | 3.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.5.5 | arithmetic_direct bounds all price totals | 3.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.5.5.1 | sweepCaps width 16 gives 1199707 | 3.5.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.5.5.2 | sweepCaps width 32 gives 4037459 | 3.5.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.5.5.3 | sweepCaps width 64 gives 47150 | 3.5.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.5.5.4 | firstPrice_sum gives 388974387 | 3.5.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.5.5.5 | midPrice_sum gives 9256927 | 3.5.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.5.5.6 | spillTotal separately pays 21242 | 3.5.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.5.5.7 | dateBounds and finalCap give 114961936 | 3.5.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.5.6 | LargePort.heavy combines Physical and Arithmetic for the scaled bill | 3.5 | 6 | astra-w20 | low | S | Uniform2752LargeDirect.lean |
| 3.6 | Fit the heavy proof into the global resource gates | 3 | 2 | astra-w20 | high | M | HeavyGateEstimate2752.md |
| 3.6.1 | Account for the heavy contribution to the 32 MiB closure | 3.6 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.1.1 | Measure the additional bytes in the transitive source closure of the heavy supplier | 3.6.1 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.1.1.1 | Count the 592 new Heavy*2752.lean files at aa5d12e5a against 9b5586cc3 as 1539521 source bytes (direct computation) | 3.6.1.1 | 2 | astra-w20 | low | S | astra-w20-heavy aa5d12e5a versus 9b5586cc3 |
| 3.6.1.1.2 | Measure reachable files and additional dependencies at the eventual assembled revision (direct computation) | 3.6.1.1 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.1.1.3 | Estimate front sieve source at 0.6 MB shared plus 1.7 MB across twenty rates (direct computation) | 3.6.1.1 | 2 | astra-w20 | low | S | RetainedFrontSieve2752.md |
| 3.6.1.1.4 | Deduplicate the seven snapshot inventories by path to obtain 846 files and 14466734 bytes (direct computation) | 3.6.1.1 | 2 | astra-w20 | low | S | HeavyResourceChecks2752.md · bramcohen/astra-w20-census `1dd482577` |
| 3.6.1.2 | Deduplicate against the rest of the root and compare the complete closure to 32 MiB (direct computation) | 3.6.1 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.2 | Account for the heavy contribution to the 10 h check | 3.6 | 2 | astra-w20 | high | M | HeavyGateEstimate2752.md |
| 3.6.2.1 | Measure queued validation time for sweep certificates | 3.6.2 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.2.1.1 | Count 1170 directed sweep passes and 12870 block actions before sharing (direct computation) | 3.6.2.1 | 2 | astra-w20 | low | S | HeavyGateEstimate2752.md |
| 3.6.2.2 | Measure queued validation time for first and middle certificates counting shared modules once | 3.6.2 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.2.2.1 | Estimate front sieve kernel time with cached dependencies at 8 + 65 minutes (direct computation) | 3.6.2.2 | 2 | astra-w20 | low | S | RetainedFrontSieve2752.md |
| 3.6.2.3 | Measure queued validation time for the 408 packed final cells | 3.6.2 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.2.3.1 | Estimate only the final 3672 products, 408 sums and 51 middle tests at 4–40 seconds under the stated operand assumption (direct computation) | 3.6.2.3 | 2 | astra-w20 | med | S | astra-w20-heavy aa5d12e5a HeavyLean2752.md |
| 3.6.2.3.2 | Measure the queued cost of producing the operands, including the shared prefix fold (direct computation) | 3.6.2.3 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.2.3.3 | Count 741603853 emissions over 6120 layers in the optional integer probe (direct computation) | 3.6.2.3 | 2 | astra-w20 | med | S | HeavyGateEstimate2752.md |
| 3.6.2.4 | Compare complete root elapsed time on the prescribed host with 10 h (direct computation) | 3.6.2 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.3 | Check the 24 GiB per-module ceiling for the heavy dependencies | 3.6 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.3.1 | Measure maximum module memory for retained histories and certificates | 3.6.3 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.3.1.1 | Record the largest reported front sieve component peak at 6.6 GB (direct computation) | 3.6.3.1 | 2 | astra-w20 | low | S | RetainedFrontSieve2752.md |
| 3.6.3.2 | Measure maximum module memory for packed lanes and final certificates | 3.6.3 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |
| 3.6.3.2.1 | Count 74427 live entries at the largest logged layer in that probe (direct computation) | 3.6.3.2 | 2 | astra-w20 | med | S | HeavyGateEstimate2752.md |
| 3.6.3.3 | Check each heavy module peak against 24 GiB (direct computation) | 3.6.3 | 2 | astra-w20 | high | S | HeavyGateEstimate2752.md |

## 4. Measure and lookup

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 4 | Realize the source law, common exterior, free completions, live fees and physical lookup on one installed population | 1.1 | 1 | astra-w21 | high | L | OpenMath2752 §1 + ReaderLocalInputs2752 |
| 4.1 | R4.rep, hu and full for prepared tags with F = productFail (L2752 D) (W2752 Ut Us Ub Uo) | 4 | 5 | astra-w21 | low | S | ReaderMeasureCount2752 prepared (bramcohen/astra-w21-measure 113930c70) |
| 4.1.1 | Represents via exchanged_rep and the atom mass at every original source key | 4.1 | 5 | astra-w21 | low | S | ReaderMeasureRep2752 represents (bramcohen/astra-w21-measure 113930c70) |
| 4.1.1.1 | The actual coefficient redraw puts inverse layout count times inverse fibre size on each representative | 4.1.1 | 5 | astra-w21 | low | S | ReaderMeasurePoint2752 redraw_point (bramcohen/astra-w21-measure 113930c70) |
| 4.1.1.1.1 | Compute the filtered singleton reward in Counter92.redraw_mean at the unique layout of r | 4.1.1.1 | 5 | astra-w21 | low | S | ReaderMeasurePoint2752 redraw_point (bramcohen/astra-w21-measure 113930c70) |
| 4.1.1.2 | Multiply by the independent secret and D-table probabilities, including overwritten coordinates | 4.1.1 | 5 | astra-w21 | low | S | ReaderMeasureRep2752 original_point + ReaderMeasurePoint2752.product_point (bramcohen/astra-w21-measure 113930c70) |
| 4.1.1.2.1 | Compute the singleton sums of the two binds with uniform masses 1/card SecretKey and 1/card (D → Ans) | 4.1.1.2 | 5 | astra-w21 | low | S | ReaderMeasureRep2752 original_point + ReaderMeasurePoint2752.product_point (bramcohen/astra-w21-measure 113930c70) |
| 4.1.1.3 | Sum adaptive block decorations and private coins to recover the same Root.point | 4.1.1 | 5 | astra-w21 | low | S | Uniform2752ReaderTagLaw.lean mass + Uniform2752ReaderTagRoot.lean (main 9b5586cc3) |
| 4.1.1.3.1 | Compute each branch contribution by summing every unused reply with total weight one | 4.1.1.3 | 3 | astra-w21 | low | S | Uniform2752ReaderTagLaw.lean mass + Uniform2752ReaderTagRoot.lean |
| 4.1.1.3.2 | Sum the private coin probabilities to one at fixed source key | 4.1.1.3 | 3 | astra-w21 | low | S | Uniform2752ReaderTagLaw.lean mass + Uniform2752ReaderTagRoot.lean |
| 4.1.1.4 | Projection through completion, padding and column copies preserves each source atom | 4.1.1 | 5 | astra-w21 | low | S | ReaderMeasureSwap2752 exchanged_rep, twice, stable (bramcohen/astra-w21-measure 113930c70) |
| 4.1.1.4.1 | Count preimages of a fixed table by the inverse permutation on the exchanged slots and the unused spare factors | 4.1.1.4 | 5 | astra-w21 | low | S | ReaderMeasureSwap2752 exchanged_rep, twice, stable (bramcohen/astra-w21-measure 113930c70) |
| 4.1.2 | hu follows by projecting usability from T.live | 4.1 | 5 | astra-w21 | low | S | ReaderMeasureCount2752 prepared (bramcohen/astra-w21-measure 113930c70) |
| 4.1.2.1 | Unfold live as usability and strictly positive mass | 4.1.2 | 5 | astra-w21 | low | S | ReaderMeasureCount2752 prepared (bramcohen/astra-w21-measure 113930c70) |
| 4.1.3 | full includes every usable key of positive mass | 4.1 | 5 | astra-w21 | low | S | ReaderMeasureCount2752 prepared (bramcohen/astra-w21-measure 113930c70) |
| 4.1.3.1 | Pair the two conjuncts in the definition of live | 4.1.3 | 5 | astra-w21 | low | S | ReaderMeasureCount2752 prepared (bramcohen/astra-w21-measure 113930c70) |
| 4.1.4 | Instantiate the prepared selector, D and normalized calls with the actual reader and panel family | 4.1 | 1 | astra-w21 | med | M | ReaderLocalInputs2752 §1 |
| 4.1.4.1 | Form D by finite union of bank, setup, all messages, retained and test footprints before sampling | 4.1.4 | 3 | astra-w21 | low | S | SignLogInstalledGridSource2752 §§4–5 (bramcohen/astra-w21-measure 113930c70) |
| 4.1.4.1.1 | Check each inclusion by finite union membership | 4.1.4.1 | 3 | astra-w21 | low | S | SignLogInstalledGridSource2752 §§4–5 (bramcohen/astra-w21-measure 113930c70) |
| 4.1.4.2 | Identify the four calls and owner entry/retry with the row definitions used for R1–R3 | 4.1.4 | 3 | astra-w21 | med | M | ReaderSourceRows2752 §1 at bramcohen/astra-w21-measure cb53a0247 (normalized calls) |
| 4.1.4.2.1 | Check the enabled, endpoint and carry arguments of each projected row against R1 | 4.1.4.2 | 3 | astra-w21 | med | M | ReaderSourceRows2752 §1 at bramcohen/astra-w21-measure cb53a0247 |
| 4.1.4.3 | Identify the live selector and record with the R6 leaf on the same positive copy | 4.1.4 | 1 | astra-w21 | med | M | SignLogInstalledGridSource2752 §6 count equations (bramcohen/astra-w21-measure 113930c70) |
| 4.1.4.3.1 | Compare the selector readout with the actual R6 service data field by field | 4.1.4.3 | 1 | astra-w21 | med | M | ReaderPreparation2752 + ReaderMeasureProof2752 §4.1 |
| 4.2 | CM gives exterior mass divided by 2^256 at every column and one usable mask on the actual signed rows | 4 | 4 | astra-w21 | high | L | ReaderPoolLaw2752 §§7–8 at bramcohen/astra-w21-measure 4aec33dc0 + NonceServiceAudit2752 at bramcohen/astra-w22-nonce e1125ad38 (conditional) |
| 4.2.1 | Factory.law gives CM for any policy with snapshot service | 4.2 | 5 | astra-w21 | low | S | ReaderMeasureLaw2752 law (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.1 | Form the protected footprint covering the endpoint, first layer, lower layers and owner calls | 4.2.1 | 5 | astra-w21 | low | S | ReaderMeasureFoot2752 Policy.kept (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.1.1 | Include every indexed endpoint by the endpoint disjunct of Policy.foot | 4.2.1.1 | 5 | astra-w21 | low | S | ReaderMeasureFoot2752 Policy.kept (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.1.2 | Include each HT3 need at the actual tau by the firstLayer disjunct | 4.2.1.1 | 5 | astra-w21 | low | S | ReaderMeasureFoot2752 Policy.kept (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.1.3 | Include HT2, HT1, HT0 needs by projecting the three lower disjuncts | 4.2.1.1 | 5 | astra-w21 | low | S | ReaderMeasureFoot2752 Policy.kept (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.1.4 | Include the owner need at every clear place by the lastLayer disjunct | 4.2.1.1 | 5 | astra-w21 | low | S | ReaderMeasureFoot2752 Policy.kept (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.2 | Replacement outside the footprint preserves every adaptive decision and the footprint | 4.2.1 | 5 | astra-w21 | low | S | ReaderMeasureFootStable2752 freeze_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.2.1 | Compare upper runs on two completions through the first different read | 4.2.1.2 | 5 | astra-w21 | low | S | ReaderMeasureNeed2752 + ReaderMeasureContext2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.2.1.1 | Compute the next request from the equal prefix and use the recorded reply at its index | 4.2.1.2.1 | 5 | astra-w21 | low | S | ReaderMeasureNeed2752 + ReaderMeasureContext2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.2.2 | Compare owner first returns including the no-return case on two completions | 4.2.1.2 | 5 | astra-w21 | low | S | ReaderMeasureReturn2752 first_iff + ReaderMeasureOwnerNeed2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.2.2.1 | For each finite prefix compute the next live state using retained queries, then test first return in both directions | 4.2.1.2.2 | 5 | astra-w21 | low | S | ReaderMeasureReturn2752 first_iff + ReaderMeasureOwnerNeed2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.3 | Two secret columns at fixed exterior have identical productFail decisions | 4.2.1 | 5 | astra-w21 | low | S | ReaderMeasureMask2752 same_failure (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.3.1 | Evaluate failure at the normalized key by the four decision projections | 4.2.1.3 | 5 | astra-w21 | low | S | ReaderMeasureMask2752 same_failure (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.3.1.1 | Expand productFail at a place and split at the first failed layer | 4.2.1.3.1 | 5 | astra-w21 | low | S | ReaderMeasureMask2752 same_failure (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.3.2 | Compare the clear-place owner predicate on the two copies using 4.2.1.2 | 4.2.1.3 | 5 | astra-w21 | low | S | ReaderMeasureMask2752 same_failure (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.3.2.1 | Compute the owner input from the common upper carry or discard the blocked place | 4.2.1.3.2 | 5 | astra-w21 | low | S | ReaderMeasureMask2752 same_failure (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.4 | Every fixed exterior has equal mass at any two secret columns | 4.2.1 | 5 | astra-w21 | low | S | ReaderMeasureCM2752 cm (bramcohen/astra-w21-measure 113930c70) |
| 4.2.1.4.1 | Sum the column-independent weights and divide by card (Half × Half) = 2^256 | 4.2.1.4 | 5 | astra-w21 | low | S | ReaderMeasureCM2752 cm (bramcohen/astra-w21-measure 113930c70) |
| 4.2.2 | R8 count of unusable rows equals lostMass times the number of rows | 4.2 | 5 | astra-w21 | low | S | ReaderMeasureCount2752 discarded (bramcohen/astra-w21-measure 113930c70) |
| 4.2.2.1 | Clear denominators once and reindex each exterior/column fibre against the reference column | 4.2.2 | 5 | astra-w21 | low | S | ReaderMeasureRows2752 fibre_card (bramcohen/astra-w21-measure 113930c70) |
| 4.2.2.1.1 | Multiply the marginal in 4.2.1.4 by the common denominator to compute each fibre cardinality | 4.2.2.1 | 5 | astra-w21 | low | S | ReaderMeasureRows2752 fibre_card (bramcohen/astra-w21-measure 113930c70) |
| 4.2.2.2 | Count the discarded rows by the common usability predicate | 4.2.2 | 5 | astra-w21 | low | S | ReaderMeasureCount2752 discarded (bramcohen/astra-w21-measure 113930c70) |
| 4.2.2.2.1 | Expand lostMass as the finite sum of weights times the unusable indicator | 4.2.2.2 | 5 | astra-w21 | low | S | ReaderMeasureCount2752 discarded (bramcohen/astra-w21-measure 113930c70) |
| 4.2.3 | Identify a single installed member and its weighted source copy before the two key coordinates are chosen | 4.2 | 3 | astra-w21 | high | L | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1 | Couple the tag tickets and physical pool with the frozen record without duplicating independent copies of dependent data | 4.2.3 | 3 | astra-w21 | high | M | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1.1 | Compute joint fibre sizes for each source decoration, private coin and physical prescription | 4.2.3.1 | 3 | astra-w21 | high | L | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1.1.1 | For the abstract conditional construction use the independent Pool table solely for originalAt | 4.2.3.1.1 | 3 | astra-w21 | med | S | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1.1.1.1 | Multiply independent raw and ordinary multiplicities and divide by their full cardinalities to cancel them | 4.2.3.1.1.1 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1.1.2 | Compare the conditional law at fixed source key and private coin with the forward construction in 4.6.1 | 4.2.3.1.1 | 3 | astra-w21 | high | M | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1.1.2.1 | Identify the coin law at every source key including noninjective private ticket encodings | 4.2.3.1.1.2 | 3 | astra-w21 | high | M | SignLogInstalledGridSource2752 §6 count equations (bramcohen/astra-w21-measure 113930c70) |
| 4.2.3.1.1.2.2 | Compute the weight of each retained record after summing unused original replies and selector decorations | 4.2.3.1.1.2 | 3 | astra-w21 | high | M | ReaderMixture2752 + ReaderMeasureProof2752 §4.1 |
| 4.2.3.1.1.2.3 | Assign zero-weight conditioning events the default without increasing the joint weight | 4.2.3.1.1.2 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1.1.3 | Use the same spare denominator for every nonempty fibre, with separate prefix tape tickets | 4.2.3.1.1 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1.1.3.1 | Count repeated intervals by dividing the common multiple by each positive denominator | 4.2.3.1.1.3 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1.1.4 | Reconcile SignedRow.prepare with the intended conditional record using the actual independent Pool coordinates | 4.2.3.1.1 | 3 | astra-w21 | high | L | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.2.3.1.1.4.1 | Installed.source.agree identifies Δ.bg on D with the Pool table by evaluating extend | 4.2.3.1.1.4 | 5 | astra-w21 | low | S | ReaderInstalledSource2752 agree vs SignLogInstalledGridSource2752 §6 (bramcohen/astra-w21-measure 113930c70) |
| 4.2.3.1.1.4.2 | GenuineSource.template places the Pool raw ticket at the installed coefficient requests by definition | 4.2.3.1.1.4 | 5 | astra-w21 | low | S | SignLogInstalledGridColumn2752 GenuineSource.template (bramcohen/astra-w21-measure 113930c70) |
| 4.2.3.1.1.4.3 | Independent fair ticket and Pool bits disagree in two of four outcomes, ruling out pointwise identification | 4.2.3.1.1.4 | 2 | astra-w21 | low | S | SignLogInstalledGridSource2752 §6 independent copy example (bramcohen/astra-w21-measure 113930c70) |
| 4.2.3.1.1.4.4 | Transport the joint law at fixed raw and private tickets by reindexing the inner live predicate | 4.2.3.1.1.4 | 3 | astra-w21 | high | L | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.1 | Give the pre-overwrite ordinary table a uniform marginal at each raw and private ticket before testing eligibility | 4.2.3.1.1.4.4 | 3 | astra-w21 | high | M | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.1.1 | Multiply the conditional full assignment factors from 4.6.1.2, restoring candidate-address dummies | 4.2.3.1.1.4.4.1 | 3 | astra-w21 | med | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.1.2 | Integrate selector and options before conditioning on a tag by the singleton raw_ev test | 4.2.3.1.1.4.4.1 | 3 | astra-w21 | med | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.2 | Old and decoded usability fractions agree at fixed raw and coin tickets | 4.2.3.1.1.4.4 | 3 | astra-w21 | med | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.2.1 | at_key computes the normalized failure without inspecting the raw or secret arguments | 4.2.3.1.1.4.4.2 | 5 | astra-w21 | low | S | ReaderMeasureMask2752 at_key (bramcohen/astra-w21-measure 113930c70) |
| 4.2.3.1.1.4.4.2.2 | Sum usability over normalized originals and multiply by the fixed ticket counts | 4.2.3.1.1.4.4.2 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.3 | decode_kernel realizes the posterior at fixed tickets and actual ordinary table | 4.2.3.1.1.4.4 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.3.1 | nn follows by nonnegative atom mass times a positive inverse | 4.2.3.1.1.4.4.3 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.3.2 | one follows by cancelling the ordinary marginal of 4.2.3.1.1.4.4.1 | 4.2.3.1.1.4.4.3 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.3.3 | Count the dependent sum of the cleared integer interval lengths | 4.2.3.1.1.4.4.3 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.4 | match_rows gives a permutation carrying old readiness to decoded readiness within fixed ticket pairs | 4.2.3.1.1.4.4 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.4.1 | same follows by multiplying equal usable fractions, then subtracting for the complement | 4.2.3.1.1.4.4.4 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.4.2 | Compute both composites by applying inverse equivalences on the same ticket and status fibre | 4.2.3.1.1.4.4.4 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.5 | Transport through flatten leaving independent prefix, suffix and spare factors unchanged | 4.2.3.1.1.4.4 | 3 | astra-w21 | med | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.5.1 | Compute both inverse index projections by cancellation of the row permutation | 4.2.3.1.1.4.4.5 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.5.2 | Evaluate the fixed raw and coin projections at the transported member | 4.2.3.1.1.4.4.5 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.6 | Localize the enlarged prescriptions to a reduced record before invoking the free-word cylinder count | 4.2.3.1.1.4.4 | 3 | astra-w21 | high | M | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.6.1 | Count one revealed word by division by M on a fresh address, leaving multiplicity unchanged on repeats | 4.2.3.1.1.4.4.6 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§1–5 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.2.3.1.1.4.4.6.2 | Compare the enlarged mask on two fills with the same exposed words, including keptScan and rootCells | 4.2.3.1.1.4.4.6 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §§7–8 at bramcohen/astra-w21-measure 4aec33dc0 + NonceServiceAudit2752 at bramcohen/astra-w22-nonce e1125ad38 (conditional) |
| 4.2.3.1.1.4.4.6.2.1 | Compare adaptive top queries by the first different request and the common previous answers | 4.2.3.1.1.4.4.6.2 | 4 | astra-w21 | med | S | ReaderPoolLaw2752 §§7–8 at bramcohen/astra-w21-measure 4aec33dc0 + NonceServiceAudit2752 at bramcohen/astra-w22-nonce e1125ad38 (conditional) |
| 4.2.3.1.1.4.4.6.2.2 | Compute the merge and two repeat addresses in order on the common optional pair | 4.2.3.1.1.4.4.6.2 | 4 | astra-w21 | med | S | ReaderPoolLaw2752 §§7–8 at bramcohen/astra-w21-measure 4aec33dc0 + NonceServiceAudit2752 at bramcohen/astra-w22-nonce e1125ad38 (conditional) |
| 4.2.3.2 | Require one common tree, deep labels, lookup and release rules across the two key columns | 4.2.3 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 |
| 4.2.3.2.1 | Check each supplied field factors through the common member, including the menu in section 2 | 4.2.3.2 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 |
| 4.2.3.3 | Transport count to the installed carrier including unused fallback rows | 4.2.3 | 5 | astra-w21 | med | M | Uniform2752NoncePoolScope unusableMass (bramcohen/astra-w22-nonce 16bdc0301) |
| 4.2.3.3.1 | Multiply the number of bad tickets by the constant private pool and local choice multiplicities | 4.2.3.3 | 5 | astra-w21 | low | S | Uniform2752NoncePoolScope unusableMass (bramcohen/astra-w22-nonce 16bdc0301) |
| 4.3 | FF on the same book gives uniform free words and suffix tape conditional on each required schedule class | 4 | 4 | astra-w21 | high | L | ReaderPoolLaw2752 §§7–8 at bramcohen/astra-w21-measure 4aec33dc0 + NonceServiceAudit2752 at bramcohen/astra-w22-nonce e1125ad38 (conditional) |
| 4.3.1 | Space.ff holds for every fine-index predicate P with cells constantly N on P | 4.3 | 5 | astra-w21 | low | S | ReaderMeasureFF2752 ff (bramcohen/astra-w21-measure 113930c70) |
| 4.3.1.1 | Identify the assignment type over N as Words N × Tape n | 4.3.1 | 5 | astra-w21 | low | S | ReaderMeasureFF2752 ff (bramcohen/astra-w21-measure 113930c70) |
| 4.3.1.1.1 | Compute the product cardinality (2^256)^(N.card+n) | 4.3.1.1 | 5 | astra-w21 | low | S | ReaderMeasureFF2752 ff (bramcohen/astra-w21-measure 113930c70) |
| 4.3.1.2 | Sum each singleton assignment over P without dividing by the mass of P | 4.3.1 | 5 | astra-w21 | low | S | ReaderMeasureFF2752 ff (bramcohen/astra-w21-measure 113930c70) |
| 4.3.1.2.1 | Evaluate the dependent pair indicator by cases on membership in P and equality of the two components | 4.3.1.2 | 5 | astra-w21 | low | S | ReaderMeasureFF2752 ff (bramcohen/astra-w21-measure 113930c70) |
| 4.3.2 | Factory.placement matches normalized free addresses to physical free addresses | 4.3 | 5 | astra-w21 | low | S | ReaderMeasureMatch2752 placement (bramcohen/astra-w21-measure 113930c70) |
| 4.3.2.1 | Protect reference coefficient requests and read back the raw table at any column | 4.3.2 | 5 | astra-w21 | low | S | ReaderMeasureFactory2752 raw + ReaderMeasureRecord2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.3.2.1.1 | Compute gather on the distinguished indexed addresses at the chosen seed | 4.3.2.1 | 5 | astra-w21 | low | S | ReaderMeasureFactory2752 raw + ReaderMeasureRecord2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.3.2.2 | Compose the four chain permutations with the actual rebase, rejecting protected or nonfree images | 4.3.2 | 5 | astra-w21 | low | S | ReaderMeasureMatch2752 sent + ReaderMeasureAccept2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.3.2.2.1 | Test the finite free guard and use inverse permutations to recover any accepted source | 4.3.2.2 | 5 | astra-w21 | low | S | ReaderMeasureMatch2752 sent + ReaderMeasureAccept2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.3.2.3 | Complete the partial injection by padding and recover the matched answers | 4.3.2 | 5 | astra-w21 | low | S | ReaderMeasurePadding2752 + ReaderMeasurePlaced2752.answer (bramcohen/astra-w21-measure 113930c70) |
| 4.3.2.3.1 | Count the two unused complements after removing the same number of matched pairs | 4.3.2.3 | 5 | astra-w21 | low | S | ReaderMeasurePadding2752 + ReaderMeasurePlaced2752.answer (bramcohen/astra-w21-measure 113930c70) |
| 4.3.2.3.2 | Evaluate the inverse at a matched physical address | 4.3.2.3 | 5 | astra-w21 | low | S | ReaderMeasurePadding2752 + ReaderMeasurePlaced2752.answer (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3 | Show that the concrete schedule and release class uses only the fine index of this very placement | 4.3 | 3 | astra-w21 | high | L | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.3.3.1 | Compute the prescriptions and free set from the frozen record before supplying free words or tape | 4.3.3 | 3 | astra-w21 | high | M | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.3.3.1.1 | Compare two completions on all prescribed packet classes using the actual PM placement | 4.3.3.1 | 3 | astra-w21 | high | M | ReaderPoolLaw2752 §§2–5,7–8 at bramcohen/astra-w21-measure 4aec33dc0 (conditional on owner and menu) |
| 4.3.3.2 | Every required normalized coordinate has an accepted match or an explicit retained readback | 4.3.3 | 1 | astra-w21 | high | M | ReaderMeasureAccept2752 chain_send, guard premises open (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.2.1 | Check the rejection guard on each required machine query including malformed packets | 4.3.3.2 | 1 | astra-w21 | high | M | ReaderMeasureAccept2752 chain_send + ReaderMeasureProof2752 §1.1 (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.3 | Retain the schedule as a function of possible suffixes and the private coins without conditioning on the realized suffix | 4.3.3 | 4 | astra-w21 | med | M | ReaderMeasureProof2752 §4.4 + ReaderMeasureRecheck2752 |
| 4.3.3.3.1 | Compare schedule functions across two fills at an arbitrary common trial tape | 4.3.3.3 | 5 | astra-w21 | high | M | SignLogInstalledGridCarrier2752 Template.fibres schedule (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.3.1.1 | Evaluate the first differing service transition from its frozen fields and the proposed tape | 4.3.3.3.1 | 5 | astra-w21 | high | M | SignLogInstalledGridCarrier2752 Template.fibres schedule (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4 | Transport the assignment equality through the installed carrier and R9 coarse projection | 4.3.3 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §§7–8 at bramcohen/astra-w21-measure 4aec33dc0 + NonceServiceAudit2752 at bramcohen/astra-w22-nonce e1125ad38 (conditional) |
| 4.3.3.4.1 | Compute the multiplicity of each assignment in the installed fibre under 4.2.3 | 4.3.3.4 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §§7–8 at bramcohen/astra-w21-measure 4aec33dc0 + NonceServiceAudit2752 at bramcohen/astra-w22-nonce e1125ad38 (conditional) |
| 4.3.3.4.1.1 | Template.fibres arranges the actual expanded carrier at the chosen back with free words and suffix as separate factors | 4.3.3.4.1 | 5 | astra-w21 | low | S | SignLogInstalledGridCarrier2752 Template.fibres (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.1.1 | point composes arrange and link, recovering the member by the inverse maps | 4.3.3.4.1.1 | 5 | astra-w21 | low | S | SignLogInstalledGridCarrier2752 Template.fibres (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.1.2 | words evaluates decode after its inverse, then swaps the same free cells twice | 4.3.3.4.1.1 | 5 | astra-w21 | low | S | SignLogInstalledGridCarrier2752 Template.fibres (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.1.3 | suffix projects the unchanged Tp n factor | 4.3.3.4.1.1 | 5 | astra-w21 | low | S | SignLogInstalledGridCarrier2752 Template.fibres (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.1.4 | fixed projects the same private coin at every word and suffix choice | 4.3.3.4.1.1 | 5 | astra-w21 | low | S | SignLogInstalledGridCarrier2752 Template.fibres (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.1.5 | schedule substitutes hd and hk into the schema expression | 4.3.3.4.1.1 | 5 | astra-w21 | low | S | SignLogInstalledGridCarrier2752 Template.fibres (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.2 | Instantiate hd and hk for the chosen template | 4.3.3.4.1 | 5 | astra-w21 | med | M | SignLogInstalledGridColumn2752 GenuineSource.template hd and hk (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.2.1 | hd compares the deep layer of the gate and the common exposed member | 4.3.3.4.1.2 | 5 | astra-w21 | med | S | SignLogInstalledGridColumn2752 GenuineSource.template hd and hk (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.2.2 | hk compares the installed key with key i j at each gate | 4.3.3.4.1.2 | 5 | astra-w21 | med | S | SignLogInstalledGridColumn2752 GenuineSource.template hd and hk (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.3 | Sum over extras fixing the schedule class, retaining the full multiplicity of each free assignment | 4.3.3.4.1 | 3 | astra-w21 | low | S | SignLogInstalledGridSource2752 §6 count equations (bramcohen/astra-w21-measure 113930c70) |
| 4.3.3.4.1.3.1 | Count the copies of each fixed pair in the product by projecting to the extras coordinate | 4.3.3.4.1.3 | 3 | astra-w21 | low | S | SignLogInstalledGridSource2752 §6 count equations (bramcohen/astra-w21-measure 113930c70) |
| 4.4 | R10 supplies all live hit and fee bounds for the same selected grid and source charges | 4 | 1 | astra-w21 | high | L | ReaderLiveCounts2752 + ReaderMeasureProof2752 §5 |
| 4.4.1 | Define D0, M, A by suffix hit counts, Jx by states, and H0, Z, Hu, star by live kinds, zero off usability | 4.4 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.1.1 | hD0 retains one HitDQ term of the indicator sum if a witness exists | 4.4.1 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.1.2 | hM retains one HitMid term of the indicator sum if a witness exists | 4.4.1 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.1.3 | hA retains one HitUp term of the indicator sum if a witness exists | 4.4.1 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.1.4 | hJ is reflexivity on usable copies | 4.4.1 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.1.5 | d0 follows by summing zeros and ones for D0 | 4.4.1 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.1.6 | m0 follows by summing zeros and ones for M | 4.4.1 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.1.7 | a0 follows by summing zeros and ones for A | 4.4.1 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.1.8 | z0 follows by counting middle steps | 4.4.1 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.1.9 | j0 follows by casting the natural J count | 4.4.1 | 3 | astra-w21 | low | S | ReaderLiveCounts2752 §1 + ReaderLiveFees2752.lean |
| 4.4.2 | Transport conditional atom bounds at a pre-answer step to grid sums over all three indices | 4.4 | 4 | astra-w21 | med | M | ReaderMeasureProof2752 §5.1 + ReaderMeasureRecheck2752 |
| 4.4.2.1 | Partition by location, permitted frozen data, bid row and active bit without the tested value | 4.4.2 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.1 + ReaderMeasureRecheck2752 |
| 4.4.2.1.1 | Compute class mass by summing the indicators of each distinct finite key | 4.4.2.1 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.1 + ReaderMeasureRecheck2752 |
| 4.4.2.2 | Sum the fixed-guess inequalities over classes and steps including empty classes | 4.4.2 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.1 + ReaderMeasureRecheck2752 |
| 4.4.2.2.1 | Distribute the rate over the class sum and interchange the finite sums | 4.4.2.2 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.1 + ReaderMeasureRecheck2752 |
| 4.4.2.3 | Transfer both sides through 4.2.3 using the same selected row and suffix | 4.4.2 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§1 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.2.3.1 | Compare the actual suffix state, usage flag and observer on each copy with the weighted sample | 4.4.2.3 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§1 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.3 | eD bounds total HitDQ by total H0 | 4.4 | 3 | astra-w21 | med | L | ReaderSuffixCharges2752 §§4–5 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.3.1 | Choose deep miss or first unavailable quarter zero without inspecting the guessed value | 4.4.3 | 4 | astra-w21 | med | S | ReaderMeasureProof2752 §5.2 D + ReaderMeasureRecheck2752 |
| 4.4.3.1.1 | Compute miss by unary or pair degree, and split quarter availability in left then right order | 4.4.3.1 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.2 D + ReaderMeasureRecheck2752 |
| 4.4.3.2 | Supply the physical uniform input kernel, preserving usability | 4.4.3 | 3 | astra-w21 | high | M | ReaderSuffixCharges2752 §§4–5 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.3.2.1 | Compare a replaced deep input with the original preparation including downstream packet moves | 4.4.3.2 | 3 | astra-w21 | high | M | ReaderLiveCounts2752 §3 D + ReaderMeasureProof2752 §5.2 |
| 4.4.3.2.2 | Compare a replaced quarter zero with the original preparation including the owner record | 4.4.3.2 | 3 | astra-w21 | high | M | ReaderLiveCounts2752 §3 D + ReaderMeasureProof2752 §5.2 |
| 4.4.3.2.3 | Count each replacement fibre by replacing back the one tested coordinate | 4.4.3.2 | 3 | astra-w21 | low | S | ReaderSuffixCharges2752 §§4–5 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.3.2.4 | Compare the normalized supplier law and usable decision on changing a deep projection, before physical placement | 4.4.3.2 | 1 | astra-w21 | high | M | ReaderSuffixCharges2752 at bramcohen/astra-w21-measure 18c7ca6ad (supplier application open) |
| 4.4.3.3 | Two such trials have equal prior service prefix, selection and submitted operand | 4.4.3 | 3 | astra-w21 | med | M | ReaderMeasureProof2752 §5.2 D + ReaderMeasureRecheck2752 |
| 4.4.3.3.1 | Earlier available uses or sign grants imply release at the present step | 4.4.3.3 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§4–5 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.3.3.1.1 | Check actual availability propagation through each deep and quarter history constructor | 4.4.3.3.1 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§4–5 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.3.3.2 | Unavailable earlier checks skip before comparing, and cached replies agree | 4.4.3.3 | 3 | astra-w21 | med | S | ReaderMeasureProof2752 §5.2 D + ReaderMeasureRecheck2752 |
| 4.4.3.3.2.1 | Evaluate the service branches on a common prefix and identical suffix draw | 4.4.3.3.2 | 3 | astra-w21 | low | S | ReaderMeasureProof2752 §5.2 D + ReaderMeasureRecheck2752 |
| 4.4.3.4 | Apply 4.4.2 with the three projection ceilings for the missing input | 4.4.3 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.2 D + ReaderMeasureRecheck2752 |
| 4.4.3.4.1 | Ordinary C projection has atom at most m by the ceiling of 2^64/131 divided by 2^(121+64) | 4.4.3.4 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.2 D + ReaderMeasureRecheck2752 |
| 4.4.3.4.2 | At output (45,33) use the corresponding ceiling for modulus 135 and rateV | 4.4.3.4 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.2 D + ReaderMeasureRecheck2752 |
| 4.4.3.4.3 | At output (45,34) count low-half extensions at rate 2^(-128), with zero for invalid values | 4.4.3.4 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.2 D + ReaderMeasureRecheck2752 |
| 4.4.4 | eM bounds total HitMid by readerGamma times total Z | 4.4 | 1 | astra-w21 | high | L | ReaderMenuMarginal2752 request_eM + AuditPhysicalMenu_2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.1 | Choose the hidden unary or first eligible binary side before operand testing | 4.4.4 | 5 | astra-w21 | med | S | ReaderMenuChoice2752 + ReaderMenuGrid2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.1.1 | Evaluate selU or Elig in false then true order, excluding inactive slots | 4.4.4.1 | 5 | astra-w21 | low | S | ReaderMenuChoice2752 + ReaderMenuGrid2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.2 | Give the selected label conditional mass proportional to its projection mass outside the other examined labels | 4.4.4 | 1 | astra-w21 | high | L | ReaderMeasureProof2752 §2 + ReaderMeasureRecheck2752 |
| 4.4.4.2.1 | Bound exclusions by 4 at a quarter and 24 at a half, keeping distinct examined indices | 4.4.4.2 | 3 | astra-w21 | med | M | ReaderMeasureProof2752 §2 + ReaderMixture2752 owner blocks |
| 4.4.4.2.1.1 | Count the actual distinct menu indices using the section 2 owner trace | 4.4.4.2.1 | 3 | astra-w21 | med | M | ReaderMeasureProof2752 §2 + ReaderMixture2752 owner blocks |
| 4.4.4.2.2 | Compare projected control and saved ancestry across two allowed labels, permitting changed physical words and marks | 4.4.4.2 | 1 | astra-w21 | high | L | ReaderMenuScan2752 + PhysicalMenu2752 replay induction (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.2.2.1 | Move affected later unary and binary packets preserving their responses and lookup order | 4.4.4.2.2 | 3 | astra-w21 | high | M | ReaderMeasureProof2752 §2 + ReaderMixture2752 owner blocks |
| 4.4.4.2.2.1.1 | Two valid slot assignments prescribe distinct moved requests of equal total count | 4.4.4.2.2.1 | 3 | astra-w21 | med | M | ReaderMeasureProof2752 §2 + ReaderMixture2752 owner blocks |
| 4.4.4.2.2.1.1.1 | Separate binary and unary encodings by packet shape, site and degree | 4.4.4.2.2.1.1 | 3 | astra-w21 | low | S | ReaderMeasureProof2752 §2 + ReaderMixture2752 owner blocks |
| 4.4.4.2.2.1.1.2 | Compare two requests of the same shape via their recorded indices and the exclusion condition | 4.4.4.2.2.1.1 | 3 | astra-w21 | high | M | ReaderMeasureProof2752 §2 + ReaderMixture2752 owner blocks |
| 4.4.4.2.2.1.1.2.1 | Check repeated tuples and distinct cache indices at actual quarter and half requests | 4.4.4.2.2.1.1.2 | 3 | astra-w21 | high | M | ReaderMeasureProof2752 §2 + ReaderMixture2752 owner blocks |
| 4.4.4.2.2.2 | Check cache hits, repeated indices, heap order, saved ancestry and completion flags on both executions | 4.4.4.2.2 | 1 | astra-w21 | high | M | ReaderPhysicalReplay2752 + ReaderPhysicalPointers2752 + PhysicalMenu2752 (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.2.1 | Compare two cache hits through the completion flag and the stored projection without a fresh draw | 4.4.4.2.2.2 | 1 | astra-w21 | high | M | ReaderPhysicalReplay2752 + ReaderPhysicalPointers2752 + PhysicalMenu2752 (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.2.1.1 | Check the half hit restores the saved quarter links from the first completed miss | 4.4.4.2.2.2.1 | 1 | astra-w21 | high | M | ReaderPhysicalPointers2752 OwnerView.halfPointer + PhysicalMenu2752 (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.2.2 | Compare two quarter misses down degrees 7 through 0 | 4.4.4.2.2.2 | 1 | astra-w21 | high | M | ReaderPhysicalReplay2752 + ReaderPhysicalPointers2752 + PhysicalMenu2752 (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.2.2.1 | Evaluate each moved unary input and its projected next mark before the completion flag | 4.4.4.2.2.2.2 | 1 | astra-w21 | high | M | ReaderPhysicalReplay2752 walk_next + PhysicalMenu2752 (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.2.3 | Compare two half misses through both quarter links and the fixed degree-zero endpoint | 4.4.4.2.2.2 | 1 | astra-w21 | high | M | ReaderPhysicalReplay2752 + ReaderPhysicalPointers2752 + PhysicalMenu2752 (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.2.3.1 | Check link stores even when either quarter was a hit, then decode the fixed endpoint | 4.4.4.2.2.2.3 | 1 | astra-w21 | high | M | ReaderPhysicalPointers2752 + PhysicalMenu2752 half pointers (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.2.4 | Compare two resumed heaps with equal owner root operands | 4.4.4.2.2.2 | 1 | astra-w21 | high | L | ReaderPhysicalControlReplay2752 + ReaderPhysicalTrial2752 (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.2.4.1 | Compare buckets, twin decisions and cursor moves under equal owner root replies | 4.4.4.2.2.2.4 | 1 | astra-w21 | high | M | ReaderPhysicalControlReplay2752 + PhysicalMenu2752 (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.2.4.2 | Compare pauses, joins, ordered offers and the first return including saved ancestry indices | 4.4.4.2.2.2.4 | 1 | astra-w21 | high | M | ReaderPhysicalControlReplay2752 + ReaderPhysicalTrial2752 (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.4.4.2.2.3 | Compare active success, all other exclusions and the common usable mask after the move | 4.4.4.2.2 | 3 | astra-w21 | high | M | ReaderMeasureProof2752 §2 + ReaderMeasureRecheck2752 |
| 4.4.4.2.3 | Factor the remaining weight independently of the varied label under the projected replay hypotheses | 4.4.4.2 | 4 | astra-w21 | high | M | ReaderMeasureProof2752 §2, §5.2 M + ReaderMeasureRecheck2752 |
| 4.4.4.2.3.1 | Count lifts separately and sum unexamined menu cells without conditioning on their values | 4.4.4.2.3 | 4 | astra-w21 | high | M | ReaderMeasureProof2752 §2, §5.2 M + ReaderMeasureRecheck2752 |
| 4.4.4.2.3.1.1 | Count a label assignment by the product of projection fibres and the unused full words | 4.4.4.2.3.1 | 4 | astra-w21 | med | S | ReaderMeasureProof2752 §2, §5.2 M + ReaderMeasureRecheck2752 |
| 4.4.4.2.3.1.1.1 | Multiply fibre sizes for variable and fixed marks, unit multiplicity for fixed full replies, and M to the complement size | 4.4.4.2.3.1.1 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §2, §5.2 M + ReaderMeasureRecheck2752 |
| 4.4.4.2.3.1.2 | Cancel equal complement and fixed factors before normalizing the exposed slot | 4.4.4.2.3.1 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §2, §5.2 M + ReaderMeasureRecheck2752 |
| 4.4.4.2.3.1.2.1 | Sum the tested fibre sizes over allowed labels and divide by the common word count | 4.4.4.2.3.1.2 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §2, §5.2 M + ReaderMeasureRecheck2752 |
| 4.4.4.3 | Compare two allowed labels through the visible service history at the selected index | 4.4.4 | 1 | astra-w21 | high | M | ReaderMenuPrefix2752 stable_run, local premises open (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.3.1 | Verify each earlier test skips the affected hidden candidate before equality and preserves other eligible sides | 4.4.4.3 | 1 | astra-w21 | high | M | ReaderMenuScan2752 MData.ans_replay (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.3.2 | Compare prior sign grants and cached reads including the fixed lookup in 4.5 | 4.4.4.3 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §3 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.4.4.3.3 | stable_run reduces StableAt to local laws for the table-indexed public machine | 4.4.4.3 | 5 | astra-w21 | med | S | ReaderMenuPrefix2752 stable_run (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.3.3.1 | mask sends every selected hidden active index to false in the actual symbolic release state | 4.4.4.3.3 | 1 | astra-w21 | high | M | ReaderMenuPrefix2752 stable_run + PhysicalMenu2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.3.3.2 | Compare initial states of the two machines at adjacent allowed label tables | 4.4.4.3.3 | 1 | astra-w21 | high | M | ReaderMenuPrefix2752 menu_prefix + PhysicalMenu2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.3.3.3 | Compare grants at the same public state under both tables | 4.4.4.3.3 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §3 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.4.4.3.3.4 | Compare local next states at identical visible arrays when the merged mask omits the changed variable | 4.4.4.3.3 | 1 | astra-w21 | high | M | ReaderMenuPrefix2752 stable_run (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.3.3.4.1 | Paired middle scans agree with equal sources and equal unskipped words | 4.4.4.3.3.4 | 5 | astra-w21 | med | S | ReaderMenuScan2752 MData.ans_replay (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.3.3.4.1.1 | Compute skipped status from the paired heads and evaluate the first unskipped match or recurse | 4.4.4.3.3.4.1 | 5 | astra-w21 | low | S | ReaderMenuScan2752 MData.ans_replay (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.3.3.4.2 | Establish the paired list and unskipped reply premises from the physical menu | 4.4.4.3.3.4 | 1 | astra-w21 | high | M | ReaderMenuScan2752 MData.ans_replay + PhysicalMenu2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.3.3.4.3 | Check every nonmiddle transition of the augmented machine, including signature payloads | 4.4.4.3.3.4 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §3 at bramcohen/astra-w21-measure fac7cb1e4 + ReaderServiceRule2752 |
| 4.4.4.3.3.5 | Compare request fields at the selected hidden active state to establish Same | 4.4.4.3.3 | 1 | astra-w21 | high | M | ReaderMenuChoice2752 + PhysicalMenu2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.4 | Apply 4.4.2 at readerGamma | 4.4.4 | 5 | astra-w21 | low | S | ReaderMenuGrid2752 partial_eM + AuditPhysicalMenu_2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.4.1 | Compute the bound m/(1−24m) using positive 1−24m and sum of excluded masses at most 24m | 4.4.4.4 | 5 | astra-w21 | low | S | ReaderMenuGrid2752 partial_eM + AuditPhysicalMenu_2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.5 | request_eM implies the one-step mean bound from the weighted box law and StableAt | 4.4.4 | 5 | astra-w21 | med | S | ReaderMenuMarginal2752 request_eM (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.5.1 | nonneg follows by multiplying nonnegative class weights | 4.4.4.5 | 3 | astra-w21 | low | S | ReaderMenuMarginal2752 request_eM (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.5.2 | small uses the two exclusion bounds in 4.4.4.2.1 | 4.4.4.5 | 3 | astra-w21 | med | S | ReaderMenuMarginal2752 request_eM (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.5.2.1 | Compare quarter and half maxima with 24 | 4.4.4.5.2 | 3 | astra-w21 | low | S | ReaderMenuMarginal2752 request_eM (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.5.3 | law reproduces the actual population sum for every test on all three indices | 4.4.4.5 | 3 | astra-w21 | high | M | ReaderPoolLaw2752 §6 + ReaderMiddleProbe2752 §3 at bramcohen/astra-w21-measure ec6fcb778 (conditional on box masses) |
| 4.4.4.5.3.1 | Refine the label law by conditional lifts of the destination indices without changing the box weights | 4.4.4.5.3 | 3 | astra-w21 | high | M | ReaderPoolLaw2752 §6 at bramcohen/astra-w21-measure fe69fdb80 |
| 4.4.4.5.3.1.1 | lift_coordinate factors the sum over all functions choosing one lift at every box value | 4.4.4.5.3.1 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §6 at bramcohen/astra-w21-measure fe69fdb80 |
| 4.4.4.5.3.1.1.1 | one normalizes each kernel by the positive projected total | 4.4.4.5.3.1.1 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §6 at bramcohen/astra-w21-measure fe69fdb80 |
| 4.4.4.5.3.1.1.2 | Multiply one coordinate by the test and distribute the product of finite sums | 4.4.4.5.3.1.1 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §6 at bramcohen/astra-w21-measure fe69fdb80 |
| 4.4.4.5.3.1.2 | Sum over classes, dropping all zero-weight lift choices before testing pointwise laws | 4.4.4.5.3.1 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §6 at bramcohen/astra-w21-measure fe69fdb80 |
| 4.4.4.5.3.1.2.1 | Compute the zero product when any coordinate lies outside support | 4.4.4.5.3.1.2 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §6 at bramcohen/astra-w21-measure fe69fdb80 |
| 4.4.4.5.3.1.3 | Ensure the projected probe survives the lift refinement under 4.4.4.3 | 4.4.4.5.3.1 | 1 | astra-w21 | high | M | ReaderPoolLaw2752 §6 at bramcohen/astra-w21-measure fe69fdb80 |
| 4.4.4.5.3.1.3.1 | Two fair labels and two lifts with probe equal to the lift bit disprove unrestricted independent choice by taking the diagonal | 4.4.4.5.3.1.3 | 2 | astra-w21 | low | S | ReaderPoolLaw2752 §6 at bramcohen/astra-w21-measure fe69fdb80 |
| 4.4.4.5.3.1.3.2 | Compare requests at adjacent labels with a common conditional interval index and visible record | 4.4.4.5.3.1.3 | 1 | astra-w21 | high | M | ReaderPoolLaw2752 §6 at bramcohen/astra-w21-measure fe69fdb80 |
| 4.4.4.5.4 | stable instantiates 4.4.4.3.3 on each actual class | 4.4.4.5 | 3 | astra-w21 | high | M | ReaderMiddleProbe2752 §§2–3 at bramcohen/astra-w21-measure ec6fcb778 (given Same) |
| 4.4.4.5.4.1 | Identify the selected probe after adjoining the symbolic mask to the physical history | 4.4.4.5.4 | 1 | astra-w21 | high | M | ReaderMenuPrefix2752 + PhysicalMenu2752 (bramcohen/astra-w23-menu fea73fa26) |
| 4.4.4.5.5 | val gives the encoding of each active label at the installed menu | 4.4.4.5 | 3 | astra-w21 | med | S | ReaderMiddleProbe2752 §2 at bramcohen/astra-w21-measure ec6fcb778 (given slot routing) |
| 4.4.4.5.5.1 | Compute M.val at the chosen physical slot and its symbolic index | 4.4.4.5.5 | 3 | astra-w21 | med | S | ReaderMiddleProbe2752 §2 at bramcohen/astra-w21-measure ec6fcb778 |
| 4.4.4.5.6 | event bounds the step hit by the active hidden ring hit | 4.4.4.5 | 3 | astra-w21 | med | S | ReaderMiddleProbe2752 §§1–2 at bramcohen/astra-w21-measure ec6fcb778 |
| 4.4.4.5.6.1 | Evaluate HitMid at the actual suffix state against the constructed request | 4.4.4.5.6 | 3 | astra-w21 | med | S | ReaderMiddleProbe2752 §1 at bramcohen/astra-w21-measure ec6fcb778 |
| 4.4.4.5.7 | count pays one middle charge for every active request | 4.4.4.5 | 3 | astra-w21 | med | S | ReaderMiddleProbe2752 §§1–3 at bramcohen/astra-w21-measure ec6fcb778 |
| 4.4.4.5.7.1 | Evaluate the selected live kind when the request is active | 4.4.4.5.7 | 3 | astra-w21 | med | S | ReaderMiddleProbe2752 §1 at bramcohen/astra-w21-measure ec6fcb778 |
| 4.4.5 | eA bounds total HitUp by total Hu | 4.4 | 3 | astra-w21 | high | L | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.1 | Select a chain start or interior by membership and unavailability alone | 4.4.5 | 4 | astra-w21 | med | S | ReaderMeasureProof2752 §5.2 case 3a + ReaderMeasureRecheck2752 |
| 4.4.5.1.1 | Split the chain index at zero and its last valid endpoint W−1 | 4.4.5.1 | 4 | astra-w21 | low | S | ReaderMeasureProof2752 §5.2 case 3a + ReaderMeasureRecheck2752 |
| 4.4.5.2 | Interior inputs have conditional atom at most rateC | 4.4.5 | 3 | astra-w21 | high | M | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.2.1 | Establish the physical independent preceding word law with a separate final coordinate | 4.4.5.2 | 3 | astra-w21 | high | M | Uniform2754WorkerThreeUpperLaw + ReaderMeasureProof2752 §5.2 |
| 4.4.5.2.2 | Compare two interior words with the moved packets, preserving eligibility and earlier replies | 4.4.5.2 | 3 | astra-w21 | high | M | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.2.2.1 | Check skip before physical equality and that no earlier released cut reads the varied coordinate | 4.4.5.2.2 | 3 | astra-w21 | high | M | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.2.3 | Compute the C ceiling in 4.4.3.4.1 and compare m to rateC | 4.4.5.2 | 3 | astra-w21 | low | S | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.3 | Starts have conditional atom at most rateP0 on the evaluation fibre | 4.4.5 | 3 | astra-w21 | med | M | ReaderMeasureFinal2752 + Uniform2754WorkerThreeUpperLaw §§1,5–6 |
| 4.4.5.3.1 | Sum raw representatives first to recover independent layout coefficients in the actual group | 4.4.5.3 | 3 | astra-w21 | high | M | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.3.1.1 | Verify the layout bijection with the coefficient blocks, including the last short group | 4.4.5.3.1 | 3 | astra-w21 | high | M | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.3.1.2 | Compare usable decision and suffix observations on two raw representatives of one layout | 4.4.5.3.1 | 1 | astra-w21 | high | M | ReaderSuffixCharges2752 at bramcohen/astra-w21-measure 18c7ca6ad (supplier application open) |
| 4.4.5.3.2 | The previously opened list has t ≤ 2g distinct points and omits the tested point | 4.4.5.3 | 4 | astra-w21 | med | S | ReaderMeasureFinal2752 + Uniform2754WorkerThreeUpperLaw §§1,5–6 |
| 4.4.5.3.2.1 | Compare repeated openings of the same leaf for agreement of screened answer and at most two zero cuts | 4.4.5.3.2 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.3.2.1.1 | Read both cuts from the actual upper placement and check release on the selected history | 4.4.5.3.2.1 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.3.2.1.2 | Identify repeated qualifying issues with the same saved screened record for their leaf | 4.4.5.3.2.1 | 1 | astra-w21 | high | M | ReaderSuffixCharges2752 at bramcohen/astra-w21-measure 18c7ca6ad (supplier application open) |
| 4.4.5.3.2.2 | Recover both bounded indices from point 22r+c+1 by division with remainder | 4.4.5.3.2 | 4 | astra-w21 | low | S | ReaderMeasureFinal2752 + Uniform2754WorkerThreeUpperLaw §§1,5–6 |
| 4.4.5.3.3 | Two polynomials agreeing on ordered prior openings reproduce the same prefix and test | 4.4.5.3 | 4 | astra-w21 | med | M | ReaderMeasureFinal2752 + Uniform2754WorkerThreeUpperLaw §§1,5–6 |
| 4.4.5.3.3.1 | Compare the recomputed physical addresses at each step without freezing the service on arbitrary histories | 4.4.5.3.3 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.3.3.1.1 | Evaluate each available and unavailable service case on the concrete upper record | 4.4.5.3.3.1 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.5.3.3.1.2 | Compare qualification, other commands and usable decision under upper start or interior replacement at fixed endpoints | 4.4.5.3.3.1 | 1 | astra-w21 | high | M | ReaderSuffixCharges2752 at bramcohen/astra-w21-measure 18c7ca6ad (supplier application open) |
| 4.4.5.3.4 | Interpolate at t and t+1 distinct points to count the evaluation fibre | 4.4.5.3 | 4 | astra-w21 | low | S | ReaderMeasureFinal2752 |
| 4.4.5.3.4.1 | Count free coefficients of the multiple of the vanishing polynomial as 2g+1−t and 2g−t | 4.4.5.3.4 | 4 | astra-w21 | low | S | ReaderMeasureFinal2752 |
| 4.4.5.3.4.2 | Divide the two powers for rate 1/F, taking zero for an invalid encoding | 4.4.5.3.4 | 4 | astra-w21 | low | S | ReaderMeasureFinal2752 |
| 4.4.5.4 | Sum the start and interior rates via 4.4.2 by disjoint case split | 4.4.5 | 3 | astra-w21 | low | S | ReaderSuffixCharges2752 §§6–8 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.6 | budget bounds floorQ·Jx + H0 + readerGamma'·Z + Hu + floorQ·star by fee pointwise | 4.4 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§2–3 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.6.1 | Identify Jx with liveJ on the actual suffix | 4.4.6 | 3 | astra-w21 | med | S | ReaderLiveCounts2752 §1 + ReaderService2752 §4 |
| 4.4.6.1.1 | Compare uncached Salt, Coef and Bottom forms with First at every step | 4.4.6.1 | 3 | astra-w21 | med | S | ReaderSuffixCharges2752 §§2–3 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.6.1.1.1 | Evaluate the concrete classifier on the three forms and on repeats | 4.4.6.1.1 | 3 | astra-w21 | med | S | ReaderSuffixCharges2752 §§2–3 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.6.2 | Match live kinds to active R6 fee rows before testing operand equality | 4.4.6 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§2–3 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.6.2.1 | Check seed, deep, guard, low, middle, upperI, upperS, suffix map to 6,2,8,7,1,9,10,6 in the installed service | 4.4.6.2 | 3 | astra-w21 | med | M | ReaderSuffixCharges2752 §§2–3 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.6.2.2 | Compute zero charge on none using dummy row zero, including halted and unusable steps | 4.4.6.2 | 3 | astra-w21 | low | S | ReaderSuffixCharges2752 §§2–3 at bramcohen/astra-w21-measure 18c7ca6ad (conditional) |
| 4.4.6.2.3 | Recover the simultaneous selectors on the priced panel from exposed records alone | 4.4.6.2 | 1 | astra-w21 | high | M | ReaderSuffixCharges2752 at bramcohen/astra-w21-measure 18c7ca6ad (supplier application open) |
| 4.4.6.3 | Apply budget_of_kinds after the row match | 4.4.6 | 3 | astra-w21 | low | S | ReaderLiveFees2752.lean budget_of_kinds |
| 4.4.6.3.1 | Check each actionTable2752 price by rational arithmetic and sum stepCharge_split | 4.4.6.3 | 3 | astra-w21 | low | S | ReaderLiveFees2752.lean budget_of_kinds |
| 4.4.7 | R8 source compares mean fee plus marker with the weighted restAt on exactly these copies | 4.4 | 1 | astra-w21 | med | M | SignLogInstalledGridSource2752 §6 count equations + Uniform2752ReaderSource.lean (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1 | Compare the actual paid suffix and marker with the R6 slot at every usable source tag | 4.4.7 | 1 | astra-w21 | med | M | SignLogInstalledGridSource2752 §6 count equations + Uniform2752ReaderSource.lean (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.1 | source_counts.idle holds by fee zero and false marker at tag none | 4.4.7.1 | 3 | astra-w21 | low | S | SignLogInstalledGridSource2752 §6 count equations + Uniform2752ReaderSource.lean (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.2 | source_counts.active supplies the actual service, Calm and pointwise bill comparison | 4.4.7.1 | 1 | astra-w21 | med | M | SignLogInstalledGridSource2752 §6 count equations + Uniform2752ReaderSource.lean (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.2.1 | Specialize the panel before starts and options with actual pk and private coins | 4.4.7.1.2 | 1 | astra-w21 | med | M | SignLogInstalledGridSource2752 §6 count equations + Uniform2752ReaderSource.lean (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.2.1.1 | Check the slot service equality and Calm hypotheses against the R6 panel | 4.4.7.1.2.1 | 1 | astra-w21 | med | M | SignLogInstalledGridSource2752 §6 panel construction (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.2.2 | Compare schemaAt and the installed service on arbitrary earlier histories | 4.4.7.1.2 | 1 | astra-w21 | high | M | SignLogInstalledGridSource2752 §6 count equations + Uniform2752ReaderSource.lean (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.2.2.1 | Compare current grant and sign payload using the same exposed ticket and earlier annotations | 4.4.7.1.2.2 | 1 | astra-w21 | high | M | SignLogInstalledGridSource2752 §6 + ReaderServiceRule2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.2.2.2 | Evaluate frame, padding, deep, form and gate cases with the same defaults on both sides | 4.4.7.1.2.2 | 1 | astra-w21 | med | M | SignLogInstalledGridSource2752 §6 + ReaderServiceRule2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.2.3 | Compare the fee and marker with terminalPay including a hit at the last charged step | 4.4.7.1.2 | 3 | astra-w21 | med | S | SignLogInstalledGridSource2752 §6 count equations + Uniform2752ReaderSource.lean (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.2.3.1 | Expand the marker as signal on the original core or suffixHit on the cleared core and split on signal | 4.4.7.1.2.3 | 3 | astra-w21 | low | S | SignLogInstalledGridSource2752 §6 count equations + Uniform2752ReaderSource.lean (bramcohen/astra-w21-measure 113930c70) |
| 4.4.7.1.3 | source_counts.count gives the joint tag and observation law before any fallback permutation | 4.4.7.1 | 3 | astra-w21 | med | M | ReaderSourceRows2752 §§2–3 at bramcohen/astra-w21-measure cb53a0247 (fixed panel input) |
| 4.4.7.1.3.1 | Count each tag by conditional preparation intervals and the private coin marginal in 4.2.3 | 4.4.7.1.3 | 3 | astra-w21 | med | M | ReaderSourceRows2752 §§2–3 at bramcohen/astra-w21-measure cb53a0247 (fixed panel input) |
| 4.4.7.1.3.1.1 | Check that the positive eligible ticket projects to the same T.B used by the R6 panel | 4.4.7.1.3.1 | 3 | astra-w21 | med | M | ReaderSourceRows2752 §2 at bramcohen/astra-w21-measure cb53a0247 |
| 4.4.7.1.3.2 | Count the conditional start and option tables by the atomLaw tab laws | 4.4.7.1.3 | 3 | astra-w21 | high | M | ReaderSourceRows2752 §§2–3 at bramcohen/astra-w21-measure cb53a0247 (fixed panel input) |
| 4.4.7.1.3.2.1 | Verify the actual selector remains fixed when the new option table is sampled | 4.4.7.1.3.2 | 3 | astra-w21 | high | M | ReaderSourceRows2752 §2 at bramcohen/astra-w21-measure cb53a0247 |
| 4.4.7.1.3.3 | Join an independent prefix of min 4 (Q−2) draws to the actual suffix of Q−6 draws | 4.4.7.1.3 | 3 | astra-w21 | low | S | ReaderSourceRows2752 §§2–3 at bramcohen/astra-w21-measure cb53a0247 (fixed panel input) |
| 4.4.7.1.3.3.1 | Evaluate splitTape and its inverse including Q below 6, giving one preimage of each full tape | 4.4.7.1.3.3 | 3 | astra-w21 | low | S | ReaderSourceRows2752 §§2–3 at bramcohen/astra-w21-measure cb53a0247 (fixed panel input) |
| 4.4.7.1.3.4 | Multiply joint counts by the unused pool factors and 2^256 columns, then cancel against the denominator | 4.4.7.1.3 | 3 | astra-w21 | low | S | ReaderSourceRows2752 §§2–3 at bramcohen/astra-w21-measure cb53a0247 (fixed panel input) |
| 4.4.7.2 | Sum the pointwise comparisons by ticket multiplicity, zero outside eligibility | 4.4.7 | 3 | astra-w21 | low | S | SignLogInstalledGridSource2752 §6 count equations + Uniform2752ReaderSource.lean (bramcohen/astra-w21-measure 113930c70) |
| 4.5 | Use CatalogPrior restricted to OnIssued and the routed grid at every eligible signing prefix | 4 | 3 | astra-w21 | high | L | ReaderLookupSupport2752 §§7–8 at bramcohen/astra-w21-measure d6d156d55 (conditional) |
| 4.5.1 | For each kept place on this completion supply OrderAt at the actual message | 4.5 | 3 | astra-w21 | high | L | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 (given §2 suffix) |
| 4.5.1.1 | Convert activity to a successful representative at this place | 4.5.1 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 (given §2 suffix) |
| 4.5.1.1.1 | Extract the supported paid reference with its launch, hash, key, place and digest from section 2 | 4.5.1.1 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 (given §2 suffix) |
| 4.5.1.1.2 | Compare reference and actual completion at eligible upper requests and present owner ranks | 4.5.1.1 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 (given §2 suffix) |
| 4.5.1.2 | firstPaid constructs a banked first payment for the chosen place under firstHash | 4.5.1 | 5 | astra-w21 | low | S | ReaderInstalledFirstPaid2752 firstPaid + ReaderInstalledFirstOrder2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.2.1 | Compute a digest preimage for the place by filling the mark-dependent fields | 4.5.1.2 | 5 | astra-w21 | low | S | ReaderInstalledFirstPaid2752 firstPaid + ReaderInstalledFirstOrder2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.2.2 | Compare the original and firstHash boot and selected first payment | 4.5.1.2 | 5 | astra-w21 | low | S | ReaderInstalledFirstPaid2752 firstPaid + ReaderInstalledFirstOrder2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.2.2.1 | Evaluate the overridden message request and test disjointness from the earlier bank reads | 4.5.1.2.2 | 5 | astra-w21 | low | S | ReaderInstalledFirstPaid2752 firstPaid + ReaderInstalledFirstOrder2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.3 | Transfer the successful representative to a ReturnedOffer on this first payment | 4.5.1 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 (given §2 suffix) |
| 4.5.1.3.1 | Transfer the upper cut across the two messages by 4.5.2 | 4.5.1.3 | 3 | astra-w21 | med | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 (given §2 suffix) |
| 4.5.1.3.1.1 | Check launch, arrival and Eligible at both concrete payment prefixes | 4.5.1.3.1 | 3 | astra-w21 | med | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 (given §2 suffix) |
| 4.5.1.3.2 | Transfer owner success across the two digests by 2.5 | 4.5.1.3 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 (given §2 suffix) |
| 4.5.1.3.2.1 | Check both cut premises and the common carry and owner cache at those cuts | 4.5.1.3.2 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 (given §2 suffix) |
| 4.5.1.4 | orderAtOffer recovers Passed and a WinningOrder with the required pick at the same message | 4.5.1 | 5 | astra-w21 | low | S | ReaderInstalledOfferOrder2752 orderAtOffer (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.4.1 | ReturnedOffer.paidOrder supplies the upper flags and the winning owner order | 4.5.1.4 | 5 | astra-w21 | low | S | ReaderInstalledReceiptSplit2752 paidOrdered + ReaderInstalledOrderTrace2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.4.1.1 | Track the model callbacks along the physical receipt, including quiet prefixes | 4.5.1.4.1 | 5 | astra-w21 | low | S | ReaderInstalledReceiptSplit2752 paidOrdered + ReaderInstalledOrderTrace2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.4.1.1.1 | Compute each backward status update by splitting callback, retry and selection cases | 4.5.1.4.1.1 | 5 | astra-w21 | low | S | ReaderInstalledReceiptSplit2752 paidOrdered + ReaderInstalledOrderTrace2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.4.1.2 | Build ReadyOrder and rule out lost at 14 at the selected callback | 4.5.1.4.1 | 5 | astra-w21 | low | S | ReaderInstalledReceiptSplit2752 paidOrdered + ReaderInstalledOrderTrace2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.4.1.2.1 | Evaluate the retained callback count and final status at selection | 4.5.1.4.1.2 | 5 | astra-w21 | low | S | ReaderInstalledReceiptSplit2752 paidOrdered + ReaderInstalledOrderTrace2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.4.2 | Compare the firstHash and original masked traces, returning both order and upper flags | 4.5.1.4 | 5 | astra-w21 | low | S | ReaderInstalledFirstOrder2752 + ReaderInstalledOfferOrder2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.1.4.2.1 | Check tag disjointness at each masked request and evaluate pick at the common boot pair | 4.5.1.4.2 | 5 | astra-w21 | low | S | ReaderInstalledFirstOrder2752 + ReaderInstalledOfferOrder2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.2 | ringAcross transfers RingCut and the final carry across messages at one key and place with hashes equal off tag 3 | 4.5 | 3 | astra-w21 | med | L | ReaderUpperAcross2752 §§1–8 at bramcohen/astra-w21-measure 6abafc73e |
| 4.5.2.1 | Compare HT3 targets across the two launches | 4.5.2 | 4 | astra-w21 | med | M | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.1 | Verify every boot request affecting the target avoids tag 3 | 4.5.2.1 | 4 | astra-w21 | med | M | ReaderUpperAcross2752 §8 at 6abafc73e + NonceTopAudit2752 at bramcohen/astra-w22-nonce 745f07621 |
| 4.5.2.1.2 | Compare physical HT3 root and selected leaf at the common place | 4.5.2.1 | 4 | astra-w21 | med | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.1 | Evaluate both target reads at the selected leaf using the common boot trace | 4.5.2.1.2 | 4 | astra-w21 | med | S | ReaderUpperAcross2752 §8 at 6abafc73e + NonceTopAudit2752 at bramcohen/astra-w22-nonce 745f07621 |
| 4.5.2.1.2.2 | Recover the selected first-pass pair from Rep, Indexed and x17,x18 | 4.5.2.1.2 | 4 | astra-w21 | med | M | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.2.1 | Read the two word halves and nonce index from a tip Slot | 4.5.2.1.2.2 | 4 | astra-w21 | low | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.2.2 | Convert joinLR by zero extension and descend at both PairOk indices | 4.5.2.1.2.2 | 4 | astra-w21 | med | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.3 | Recover the selected retry pair from Store and Links | 4.5.2.1.2 | 4 | astra-w21 | med | M | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.3.1 | Identify both use indices by the first matching pair and Kid.idx | 4.5.2.1.2.3 | 4 | astra-w21 | low | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.3.2 | Propagate child bounds and 412 ≤ j times 2^f to the next recursive call | 4.5.2.1.2.3 | 4 | astra-w21 | med | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.4 | Transport atPair through the final register and memory frame in either branch | 4.5.2.1.2 | 4 | astra-w21 | med | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.5 | Compare the strengthened walk to pricedReturn at the first return PC | 4.5.2.1.2 | 4 | astra-w21 | med | M | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.5.1 | Convert the three LivePath constructors to Prefix at returnedPC | 4.5.2.1.2.5 | 4 | astra-w21 | low | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.5.2 | Compare elapsed lengths at summed fuel and check 4118992405 ≤ 4416094483 | 4.5.2.1.2.5 | 4 | astra-w21 | low | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.6 | Compare the new and old Returned witnesses through the same boot endpoint in one trial | 4.5.2.1.2 | 4 | astra-w21 | med | M | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.6.1 | Compose both saved word equations and the leaf nonce at the common slot | 4.5.2.1.2.6 | 4 | astra-w21 | low | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.7 | Compare the source paths of the two trials by strong induction from the shared Tree pair | 4.5.2.1.2 | 4 | astra-w21 | med | M | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.7.1 | At indices 2 and 3 use the two return registers | 4.5.2.1.2.7 | 4 | astra-w21 | low | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.1.2.7.2 | At larger indices project the child specified by parity at the common parent | 4.5.2.1.2.7 | 4 | astra-w21 | low | S | ReaderUpperAcross2752 §§6–8 at 6abafc73e + AuditUpperAcross2752 at bramcohen/astra-w23-census 280afade9 |
| 4.5.2.2 | Compare two upper entries at one layer given equal inputs | 4.5.2 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.2.1 | CallSide has equal digit, shifted parent, pad, cursor and target | 4.5.2.2 | 3 | astra-w21 | med | S | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.2.1.1 | Project each field from the layer request, equal place and input | 4.5.2.2.1 | 3 | astra-w21 | med | S | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.2.2 | Compare the two builds on active triples using the common seeds and physical tree | 4.5.2.2 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.2.2.1 | Evaluate the seed and tree reads, then check every query in the two builder cuts avoids tag 3 | 4.5.2.2.2 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.2.3 | For different secret keys replace seed equality with equality of exposed built triples and starting target | 4.5.2.2 | 4 | astra-w21 | med | M | NonceUpperAcross2752 0e643e357 + AuditReaderUpper2752 at bramcohen/astra-w19-supplier 9bde3e701 |
| 4.5.2.2.3.1 | Obtain the per-leaf nine-word agreement at two actual builders from the upper supplier | 4.5.2.2.3 | 3 | astra-w21 | high | M | NonceBuilder2752 + NonceBuilderInputs2752 at bramcohen/astra-w22-nonce 920afefd8 (fixed member) |
| 4.5.2.2.3.2 | Compare two finish traces via the one-block offer header and DirectGate.read | 4.5.2.2.3 | 4 | astra-w21 | high | M | NonceUpperAcross2752 0e643e357 + AuditReaderUpper2752 at bramcohen/astra-w19-supplier 9bde3e701 |
| 4.5.2.2.3.2.1 | Verify all first, optional second and join queries have Direct kind and are away from all leaf addresses | 4.5.2.2.3.2 | 4 | astra-w21 | low | S | NonceUpperAcross2752 0e643e357 + AuditReaderUpper2752 at bramcohen/astra-w19-supplier 9bde3e701 |
| 4.5.2.2.3.2.2 | Propagate the strengthened PublicAt condition through each retry and the final callback | 4.5.2.2.3.2 | 4 | astra-w21 | med | S | NonceUpperAcross2752 0e643e357 + AuditReaderUpper2752 at bramcohen/astra-w19-supplier 9bde3e701 |
| 4.5.2.2.3.2.3 | Replay only the finish suffix at the second hash and retain Won without transporting SelectedUpper | 4.5.2.2.3.2 | 4 | astra-w21 | med | S | NonceUpperAcross2752 0e643e357 + AuditReaderUpper2752 at bramcohen/astra-w19-supplier 9bde3e701 |
| 4.5.2.2.3.3 | Compare fullPass across two eligible payments before projecting the tree pair | 4.5.2.2.3 | 4 | astra-w21 | med | M | NonceFullPass2752 b037832bd + AuditReaderUpper2752 at bramcohen/astra-w19-supplier 9bde3e701 |
| 4.5.2.2.3.3.1 | On each reference request split cls and use firstTree then Scheduled or rawRef | 4.5.2.2.3.3 | 4 | astra-w21 | med | S | NonceFullPass2752 b037832bd + AuditReaderUpper2752 at bramcohen/astra-w19-supplier 9bde3e701 |
| 4.5.2.2.3.3.2 | On the common triple array obtain Direct and Away via treeCircuit and scan_common | 4.5.2.2.3.3 | 4 | astra-w21 | med | S | NonceFullPass2752 b037832bd + AuditReaderUpper2752 at bramcohen/astra-w19-supplier 9bde3e701 |
| 4.5.2.3 | Compare the model searches under both hashes from a single physical seek | 4.5.2 | 3 | astra-w21 | med | L | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.1 | Reindex the second Shared and ModelBuild by the common active triples and tree | 4.5.2.3 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.1.1 | Check the active index bounds and evaluate the two common reads | 4.5.2.3.1 | 3 | astra-w21 | med | S | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.2 | Apply together to base and chosen models on both sides via SeekEntry, AtSeek, Caller and Side | 4.5.2.3 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.2.1 | Check setupSeek on all four starts and compose the Side field equalities | 4.5.2.3.2 | 3 | astra-w21 | med | S | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.3 | Compare the second model under the common search hash and its own hash | 4.5.2.3 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.3.1 | Check agreement on the finish trace by heapAllowed and on the build trace separately | 4.5.2.3.3 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.3.2 | Replay the two right Selected prefixes including empty setup on the actual hash | 4.5.2.3.3 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.4 | Exclude retry and extract Selected on both sides with the same chosen pairs and SameCells | 4.5.2.3 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.4.1 | Compute the base flag under Retry.base_zero against the successful left result | 4.5.2.3.4 | 3 | astra-w21 | med | S | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.3.4.2 | Project Won.shared at the chosen models and self agreement at both bases | 4.5.2.3.4 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.4 | Payment.selectedAcross gives equal success and target for the layer from both base and chosen paths | 4.5.2 | 5 | astra-w21 | low | S | ReaderInstalledSelectedResult2752 selectedAcross (bramcohen/astra-w21-measure 113930c70) |
| 4.5.2.4.1 | Compare the two selected descents via the common chosen pairs, links and two operand cells | 4.5.2.4 | 5 | astra-w21 | low | S | ReaderInstalledSelectedResult2752 selectedAcross (bramcohen/astra-w21-measure 113930c70) |
| 4.5.2.4.1.1 | Substitute SameCells into the two finish target expressions | 4.5.2.4.1 | 5 | astra-w21 | low | S | ReaderInstalledSelectedResult2752 selectedAcross (bramcohen/astra-w21-measure 113930c70) |
| 4.5.2.4.2 | Compute each selected result from its base and chosen paths by splitting on the layer | 4.5.2.4 | 5 | astra-w21 | low | S | ReaderInstalledSelectedResult2752 selectedAcross (bramcohen/astra-w21-measure 113930c70) |
| 4.5.2.5 | Build the second chain using the first cut facts and 4.5.2.2–4 at each layer | 4.5.2 | 3 | astra-w21 | med | M | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.5.1 | Compare HT2 results at the two top entries and extend the second chain to mid | 4.5.2.5 | 3 | astra-w21 | med | S | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.5.2 | Compare HT1 results on the transferred input and extend to low | 4.5.2.5 | 3 | astra-w21 | med | S | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.2.5.3 | Compare HT0 results and pack the returned RingCut with equal final carry | 4.5.2.5 | 3 | astra-w21 | med | S | ReaderUpperAcross2752 §§1–5 at bramcohen/astra-w21-measure ddf80cc48 (given target) |
| 4.5.3 | Supply Genuine for the exposed labels of the actual inverse member | 4.5 | 3 | astra-w21 | med | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 |
| 4.5.3.1 | Show Attached for the member with the actual deep data | 4.5.3 | 5 | astra-w21 | med | M | ReaderInstalledSource2752 attachedExpanded (bramcohen/astra-w21-measure 113930c70) |
| 4.5.3.1.1 | Compare the exposed label table with the deep recursion at each installed site | 4.5.3.1 | 3 | astra-w21 | med | M | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 |
| 4.5.3.1.2 | Attached.full retains the layer, quarter, release, families and key equalities under fullGate | 4.5.3.1 | 5 | astra-w21 | low | S | ReaderInstalledSource2752 attachedExpanded (bramcohen/astra-w21-measure 113930c70) |
| 4.5.3.1.2.1 | Evaluate genuine seed readback through fullGate_genuine | 4.5.3.1.2 | 5 | astra-w21 | low | S | ReaderInstalledSource2752 attachedExpanded (bramcohen/astra-w21-measure 113930c70) |
| 4.5.3.1.3 | attached identifies seeds at the genuine address via installed_seed | 4.5.3.1 | 5 | astra-w21 | low | S | ReaderInstalledSource2752 attachedExpanded (bramcohen/astra-w21-measure 113930c70) |
| 4.5.3.2 | Show Keeps on the actual destination | 4.5.3 | 5 | astra-w21 | med | M | ReaderInstalledRoot2752 lastKeeps + ReaderInstalledQuarter2752.drawKeeps (bramcohen/astra-w21-measure 113930c70) |
| 4.5.3.2.1 | Check deep prescription readback through exchange and expansion | 4.5.3.2 | 5 | astra-w21 | med | M | ReaderInstalledRoot2752 lastKeeps + ReaderInstalledQuarter2752.drawKeeps (bramcohen/astra-w21-measure 113930c70) |
| 4.5.3.3 | cover follows by finite inclusion of every deepQuery in D | 4.5.3 | 3 | astra-w21 | low | S | ReaderLookupSupport2752 §6 at bramcohen/astra-w21-measure 71491ed04 |
| 4.5.3.4 | genuine supplies seed, unary and pair equations | 4.5.3 | 5 | astra-w21 | low | S | ReaderInstalledGenuine2752 genuine (bramcohen/astra-w21-measure 113930c70) |
| 4.5.3.4.1 | Evaluate seedNode at the genuine seed packet | 4.5.3.4 | 5 | astra-w21 | low | S | ReaderInstalledGenuine2752 genuine (bramcohen/astra-w21-measure 113930c70) |
| 4.5.3.4.2 | Evaluate Unary.decode at the unary packet with modulus 135 at (45,34) and 131 elsewhere | 4.5.3.4 | 5 | astra-w21 | low | S | ReaderInstalledGenuine2752 genuine (bramcohen/astra-w21-measure 113930c70) |
| 4.5.3.4.3 | Evaluate the ordered pair at modulus 131 | 4.5.3.4 | 5 | astra-w21 | low | S | ReaderInstalledGenuine2752 genuine (bramcohen/astra-w21-measure 113930c70) |
| 4.5.4 | Supply OnIssued from the one fixed catalog per member before expansion | 4.5 | 3 | astra-w21 | high | L | ReaderLookupSupport2752 §§7–8 at bramcohen/astra-w21-measure d6d156d55 (conditional) |
| 4.5.4.1 | Define the partial table from exposed records for all places and tickets including grants for unissued requests | 4.5.4 | 1 | astra-w21 | high | L | ReaderInstalledRoute2752 + ReaderInstalledProducer2752 §§16–17 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.4.1.1 | Enumerate supported cache and upper records without inspecting any installed completion | 4.5.4.1 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §1 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.1.2 | Compare two physical trials with the same exposed member and ticket for identical required fields | 4.5.4.1 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §2 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.1.3 | Show the actual retained ticket has a supported entry and resolve multiple records with the same key | 4.5.4.1 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §1 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.2 | Matches holds on the traced receipt in OnIssued with the same log and searches | 4.5.4 | 3 | astra-w21 | high | L | ReaderLookupSupport2752 §§7–8 at bramcohen/astra-w21-measure d6d156d55 (conditional) |
| 4.5.4.2.1 | left reads the retained half sibling record at the winning x17 | 4.5.4.2 | 1 | astra-w21 | high | M | ReaderPhysicalPointers2752 OwnerView.halfRecord (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.5.4.2.2 | right reads the retained quarter sibling at the selected half | 4.5.4.2 | 1 | astra-w21 | high | M | ReaderPhysicalPointers2752 OwnerView.halfPointer (bramcohen/astra-w19-supplier 83b7932f8) |
| 4.5.4.2.3 | answer reads the actual owner offer query at the selected callback | 4.5.4.2 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §§3,8–9 at bramcohen/astra-w21-measure ba39f0ba1 (application open) |
| 4.5.4.2.4 | bank reads the lower record at every digit cut with stride 54 | 4.5.4.2 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §9 + ReaderUpperAcross2752 §9 at bramcohen/astra-w21-measure ba39f0ba1 + NonceUpperMarks2752 at bramcohen/astra-w22-nonce 7b31a5b38 (conditional) |
| 4.5.4.2.5 | ring reads the chosen quarter word at offset 48 | 4.5.4.2 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §§3,8–9 at bramcohen/astra-w21-measure ba39f0ba1 (application open) |
| 4.5.4.2.6 | nonce identifies every stored nonce with the earlier owner trace | 4.5.4.2 | 3 | astra-w21 | med | M | ReadPathFields2752 at bramcohen/astra-w23-census 21f02827a (numeric fields) |
| 4.5.4.2.6.1 | Identify the exposed nonce entries with the selected low 32 bits at each earlier pointer plus 16 | 4.5.4.2.6 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §§7–8 at bramcohen/astra-w21-measure d6d156d55 (conditional) |
| 4.5.4.2.7 | tip decodes the retained HT3 words into the required labels | 4.5.4.2 | 3 | astra-w21 | med | M | ReadPathFields2752 at bramcohen/astra-w23-census 21f02827a (numeric fields) |
| 4.5.4.2.7.1 | Identify the exposed HT3 value with the two words at the opposite depth zero slot | 4.5.4.2.7 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §§7–8 at bramcohen/astra-w21-measure d6d156d55 (conditional) |
| 4.5.4.2.8 | path identifies all 36 ordered sibling sources at their actual indices | 4.5.4.2 | 3 | astra-w21 | med | M | ReadPathFields2752 at bramcohen/astra-w23-census 21f02827a (numeric fields) |
| 4.5.4.2.8.1 | Identify the exposed path array with all five ranges of numeric observations in the same call | 4.5.4.2.8 | 3 | astra-w21 | high | L | ReaderLookupSupport2752 §§7–8 at bramcohen/astra-w21-measure d6d156d55 (conditional) |
| 4.5.4.2.8.1.1 | Compare the owner path range with the selected ordinary ancestry | 4.5.4.2.8.1 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §§3,8–9 at bramcohen/astra-w21-measure ba39f0ba1 (application open) |
| 4.5.4.2.8.1.2 | Compare the other four ranges with the upper search returns | 4.5.4.2.8.1 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §§7–8 at bramcohen/astra-w21-measure d6d156d55 (conditional) |
| 4.5.4.3 | AlignedUpper holds at the actual first state of every lower layer | 4.5.4 | 3 | astra-w21 | high | L | ReaderLookupSupport2752 §9 + ReaderUpperAcross2752 §9 at bramcohen/astra-w21-measure ba39f0ba1 + NonceUpperMarks2752 at bramcohen/astra-w22-nonce 7b31a5b38 (conditional) |
| 4.5.4.3.1 | selected recovers the screened answer with Completed and Back status one | 4.5.4.3 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §9 + ReaderUpperAcross2752 §9 at bramcohen/astra-w21-measure ba39f0ba1 + NonceUpperMarks2752 at bramcohen/astra-w22-nonce 7b31a5b38 (conditional) |
| 4.5.4.3.2 | cells reads every placed upper bank record at the cut of the selected digit | 4.5.4.3 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §9 + ReaderUpperAcross2752 §9 at bramcohen/astra-w21-measure ba39f0ba1 + NonceUpperMarks2752 at bramcohen/astra-w22-nonce 7b31a5b38 (conditional) |
| 4.5.4.3.3 | Compare two same-ticket launches for identical selected upper digits and bank records | 4.5.4.3 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §9 + ReaderUpperAcross2752 §9 at bramcohen/astra-w21-measure ba39f0ba1 + NonceUpperMarks2752 at bramcohen/astra-w22-nonce 7b31a5b38 (conditional) |
| 4.5.4.3.4 | Connect the normalized upper reference to a successful stored path under the actual eligibility hypotheses | 4.5.4.3 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §§3,8–9 at bramcohen/astra-w21-measure ba39f0ba1 (application open) |
| 4.5.4.4 | NumericAt on the issued receipt suffices where the full Placed data of 4.5.4.2–3 are stronger than needed | 4.5.4 | 3 | astra-w21 | med | S | ReaderLookupSupport2752 §2 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.4.1 | Aligned yields Sources by the seven projected fields | 4.5.4.4 | 3 | astra-w21 | low | S | ReaderLookupSupport2752 §2 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.4.1.1 | Compute the ordered quotient vector at increasing indices 144 through 179 | 4.5.4.4.1 | 3 | astra-w21 | low | S | ReaderLookupSupport2752 §2 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.4.2 | Compare each saved value with the actual callback memory and apply savedIff to obtain SavedLink | 4.5.4.4 | 3 | astra-w21 | low | S | ReaderLookupSupport2752 §2 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.4.2.1 | Evaluate profile equality and the stored field projection at each valid saved slot | 4.5.4.4.2 | 3 | astra-w21 | low | S | ReaderLookupSupport2752 §2 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.4.3 | Match each present projection to the selected issued receipt using only its allowed grants | 4.5.4.4 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §§1–3 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.4.3.1 | Compare two issued receipts by the common ancestry, current ticket and visible cuts | 4.5.4.4.3 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §§1–3 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.4.4.3.2 | Check earlier grants and unissued table entries use no ungranted field in their presence test | 4.5.4.4.3 | 1 | astra-w21 | high | M | ReaderLookupSupport2752 §§1–3 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.5 | ofCatalog derives PriorEvidence on agreeing active signing prefixes from 4.5.1, 4.5.3 and 4.5.4 | 4.5 | 5 | astra-w21 | med | S | ReaderInstalledCatalogGrid2752 ofCatalog (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.1 | Recover the paid callback, actual issued key and retained first state via loggedPaidHit | 4.5.5 | 5 | astra-w21 | low | S | ReaderInstalledCatalog2752 loggedPaidHit (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.1.1 | Strengthen the paired receipt to retain the initial forward descent and the held values | 4.5.5.1 | 5 | astra-w21 | med | S | ReaderInstalledReceiptSplit2752 linkedReceipts (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.1.1.1 | Split the receipt at the paid callback and compute the retained coordinates of the initial front | 4.5.5.1.1 | 5 | astra-w21 | low | S | ReaderInstalledReceiptSplit2752 linkedReceipts (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.1.2 | Compute the issued key from the actual salt, message and selected digest fields | 4.5.5.1 | 5 | astra-w21 | low | S | ReaderInstalledCatalog2752 loggedPaidHit (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.2 | Matches.project computes parts and Aligned from the eight fields | 4.5.5 | 5 | astra-w21 | low | S | ReaderInstalledPieces2752 Matches.project (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.2.1 | Compute each sibling bound by the earlier source equation and its smallness test | 4.5.5.2 | 5 | astra-w21 | low | S | ReaderInstalledPieces2752 Matches.project (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3 | assemble_hit supplies a successful lookup, aligned numeric fields and SavedLink | 4.5.5 | 5 | astra-w21 | med | S | ReaderInstalledParts2752 assemble_hit (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3.1 | Compute low saved marks from the actual logged descent and Genuine | 4.5.5.3 | 5 | astra-w21 | med | S | ReaderInstalledFill2752 + ReaderInstalledProducer2752 §§19–36 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3.1.1 | Read the seed from the stamped endpoint and decode the installed node | 4.5.5.3.1 | 5 | astra-w21 | low | S | ReaderInstalledFill2752 + ReaderInstalledProducer2752 §§19–36 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3.1.2 | Propagate stored values along columns and rows to the isolated seek | 4.5.5.3.1 | 5 | astra-w21 | med | S | ReaderInstalledFill2752 + ReaderInstalledProducer2752 §§19–36 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3.1.2.1 | Compute the unary operand, pair operands and unchanged stored slots at each endpoint transition | 4.5.5.3.1.2 | 5 | astra-w21 | low | S | ReaderInstalledFill2752 + ReaderInstalledProducer2752 §§19–36 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3.1.3 | Evaluate the header and low fields at indices 1 and 4 through 47 | 4.5.5.3.1 | 5 | astra-w21 | low | S | ReaderInstalledFill2752 + ReaderInstalledProducer2752 §§19–36 (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3.2 | Compute the upper saved marks from AlignedUpper | 4.5.5.3 | 5 | astra-w21 | low | S | ReaderInstalledUpperMarks2752 AlignedUpper.read (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3.2.1 | Evaluate each selected digit from the completed answer and read its placed bank entry | 4.5.5.3.2 | 5 | astra-w21 | low | S | ReaderInstalledUpperMarks2752 AlignedUpper.read (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3.3 | Recover SavedLink from the full actual callback trace and equality of saved values | 4.5.5.3 | 5 | astra-w21 | med | S | ReaderInstalledSaved2752 savedIff (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.3.3.1 | Split and cancel the common executed prefix at the saved callback and rewrite the values | 4.5.5.3.3 | 5 | astra-w21 | low | S | ReaderInstalledSaved2752 savedIff (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.4 | OutputRows follows by routing at the picked active place and projecting Sources | 4.5.5 | 5 | astra-w21 | low | S | ReaderInstalledCatalog2752 outputOfCatalog (bramcohen/astra-w21-measure 113930c70) |
| 4.5.5.4.1 | Compute table filters, root orientation, ticket salt and field sources using the retained receipt | 4.5.5.4 | 5 | astra-w21 | low | S | ReaderInstalledCatalog2752 outputOfCatalog (bramcohen/astra-w21-measure 113930c70) |
| 4.5.6 | Instantiate the remaining catalogGrid premises on the same installed rows | 4.5 | 3 | astra-w21 | med | M | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.5.6.1 | sites includes each installation request by the scope union | 4.5.6 | 5 | astra-w21 | low | S | Uniform2752NoncePoolScope sites (bramcohen/astra-w22-nonce 16bdc0301) |
| 4.5.6.2 | inside includes trialSites by the scope union | 4.5.6 | 5 | astra-w21 | low | S | Uniform2752NoncePoolScope trials (bramcohen/astra-w22-nonce 16bdc0301) |
| 4.5.6.3 | hb includes Bank.book by the scope union | 4.5.6 | 5 | astra-w21 | low | S | Uniform2752NoncePoolScope bank (bramcohen/astra-w22-nonce 16bdc0301) |
| 4.5.6.4 | messages includes every msg r m by the scope union | 4.5.6 | 5 | astra-w21 | low | S | Uniform2752NoncePoolScope messages (bramcohen/astra-w22-nonce 16bdc0301) |
| 4.5.6.5 | scanAt is a definition. scanOfMembers proves the defaulted equality on scanRows at every usable column | 4.5.6 | 5 | astra-w21 | high | M | Uniform2752NonceTopInstalled scanOfMembers (bramcohen/astra-w22-nonce 16bdc0301) |
| 4.5.6.5.1 | Compare the actual optional boot scan with memberScan | 4.5.6.5 | 5 | astra-w21 | high | M | Uniform2752NonceTopInstalled scanOfMembers (bramcohen/astra-w22-nonce 16bdc0301) |
| 4.5.6.5.2 | activeTop upgrades the defaulted scan to a successful pair on an active sign | 4.5.6.5 | 5 | astra-w21 | low | S | ReaderInstalledRunGrid2752.activeTop at bramcohen/astra-w22-nonce 16bdc0301 |
| 4.5.6.5.2.1 | Split the optional scan and exclude none by the active signing predicate | 4.5.6.5.2 | 5 | astra-w21 | low | S | ReaderInstalledRunGrid2752.activeTop at bramcohen/astra-w22-nonce 16bdc0301 |
| 4.5.6.5.3 | Migrate ofCatalog from the all-column successful scan to activeTop after selecting the signing prefix | 4.5.6.5 | 3 | astra-w21 | med | S | ReaderLookupSupport2752 §4 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.6.5.3.1 | Rewrite the actual trial key and hash at the active member and apply activeTop before orderWitness | 4.5.6.5.3 | 3 | astra-w21 | low | S | ReaderLookupSupport2752 §4 at bramcohen/astra-w21-measure fac7cb1e4 |
| 4.5.6.5.3.1.1 | Check the route update preserves scanInput pair and activity at each member | 4.5.6.5.3.1 | 3 | astra-w21 | low | S | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.5.6.6 | atDest identifies the chosen destination and lastTableAt | 4.5.6 | 3 | astra-w21 | low | S | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.5.6.6.1 | Evaluate the choice of dest on the expanded copy | 4.5.6.6 | 3 | astra-w21 | low | S | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.5.6.7 | keyAt recovers the actual secret from base | 4.5.6 | 3 | astra-w21 | med | S | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.5.6.7.1 | Evaluate both base halves at the installed column | 4.5.6.7 | 3 | astra-w21 | med | S | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.5.6.8 | coins agree between two trials with equal base | 4.5.6 | 3 | astra-w21 | med | S | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.5.6.8.1 | Compare private coin projections after inverse indexing | 4.5.6.8 | 3 | astra-w21 | med | S | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.5.6.9 | menus supplies MenuRows at the routed rows via section 5 | 4.5.6 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.5.6.9.1 | Instantiate the menu supplier on the already routed rows and the resulting snapshot | 4.5.6.9 | 3 | astra-w21 | high | M | ReaderLookupSupport2752 §7 at bramcohen/astra-w21-measure 192e02676 + Uniform2752NoncePoolIndex at bramcohen/astra-w22-nonce 0273e681c |
| 4.6 | Room for the installed Sampling.Template at every key, coin and D-table, used by 5.1.2.5 | 4 | 1 | astra-w21 | high | L | SignLogInstalledGridSource2752 §6 + SignLogInstalledGridColumn2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.6.1 | ColumnLaw.law gives the unfiltered joint coin/table count times card (Tables D) | 4.6 | 4 | astra-w21 | high | L | ReaderPoolLaw2752 §9 at df1d40873 + AuditReaderPoolColumn2752 at bramcohen/astra-w20-census 0d9e43ae8 (conditional) |
| 4.6.1.1 | Define sample on the whole carrier with no conditioning on eligibility | 4.6.1 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §9 at df1d40873 + AuditReaderPoolColumn2752 at bramcohen/astra-w20-census 0d9e43ae8 (conditional) |
| 4.6.1.1.1 | Extend inactive preparations with uniform fallback frame and salt words at the required multiplicities | 4.6.1.1 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.1.2 | Realize conditional kernels by common spare tickets before selecting the suffix | 4.6.1.1 | 3 | astra-w21 | med | M | ReaderPoolLaw2752 §§3–4 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.6.1.1.2.1 | Clear finite denominators and count the interval for each atom including zero mass | 4.6.1.1.2 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§3–4 at bramcohen/astra-w21-measure 7f1c3d00f |
| 4.6.1.2 | Restore the forward law at fixed player coins and raw array by integrating all tag decorations | 4.6.1 | 4 | astra-w21 | high | L | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.1 | Compare two source secrets at one target column, summing the unused originals | 4.6.1.2 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.1.1 | Compute the preimage count of each raw and extended array after forgetting the source secret | 4.6.1.2.1 | 3 | astra-w21 | med | M | ReaderMeasureProof2752 §4.3 + ReaderMixture2752 |
| 4.6.1.2.2 | Restore the uniform upper block by chain inversion | 4.6.1.2 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.2.1 | Count all lifts of recorded cylinders and frozen singleton blocks including unsuccessful runs | 4.6.1.2.2 | 3 | astra-w21 | high | M | ReaderMixture2752 + Uniform2754WorkerThreeUpperLaw |
| 4.6.1.2.3 | Restore the joint deep bank by triangular reconstruction | 4.6.1.2 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.3.1 | Count the decoder fibres in descending order including genuine seed replies and unused sites | 4.6.1.2.3 | 3 | astra-w21 | med | M | Uniform2754WorkerThreeDeepRead §2.2 + ReaderMeasureProof2752 §4.3 |
| 4.6.1.2.4 | Restore the owner block conditional on higher records and the deep bank | 4.6.1.2 | 4 | astra-w21 | high | L | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.4.1 | Compare the normalized and physical owner executions under the inverse change of base | 4.6.1.2.4 | 3 | astra-w21 | high | M | ReaderMixture2752 owner blocks + ReaderMeasureProof2752 §2 |
| 4.6.1.2.4.2 | Count status and record preimages, respecting partial writes, inactive prescriptions and duplicate labels | 4.6.1.2.4 | 3 | astra-w21 | high | M | ReaderMixture2752 owner blocks + ReaderMeasureProof2752 §2 |
| 4.6.1.2.5 | Restore frame answers by integrating selectors and options with raw_ev | 4.6.1.2 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.5.1 | Check the actual selector precedes options and compute each conditional frame multiplicity | 4.6.1.2.5 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.6 | Restore high salt words and starts independently at the target salt key | 4.6.1.2 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.6.1 | Check start and high-part joint multiplicities at every retained message | 4.6.1.2.6 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.7 | Restore every other unprescribed coordinate from uniform background or free input | 4.6.1.2 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.2.7.1 | Check disjointness and complement counts including malformed queries and unused alternatives | 4.6.1.2.7 | 3 | astra-w21 | med | M | ReaderMeasureProof2752 §§1,4.3 |
| 4.6.1.3 | Compare the unfiltered counts at two target columns at fixed raw and private tickets | 4.6.1 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.3.1 | Show the unused candidate backgrounds sum out without conditioning on a decoded tag | 4.6.1.3 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.3.2 | Count dummy preimages by the three overwritten subarray sizes | 4.6.1.3 | 4 | astra-w21 | low | S | ReaderPoolLaw2752 §§9–10 at e45f27d39 + NonceColumnAudit2752 at bramcohen/astra-w22-nonce e10bcd73c (conditional) |
| 4.6.1.4 | Convert joint probabilities to counts by cancelling the common carrier denominator and multiplying by card (Tables D) | 4.6.1 | 3 | astra-w21 | low | S | ReaderPoolLaw2752 §§3–4,9 at bramcohen/astra-w21-measure df1d40873 |
| 4.6.2 | ColumnLaw.live_eq identifies sample with overlay at every eligible row and every completion | 4.6 | 4 | astra-w21 | high | L | ReaderPoolLaw2752 §9 at df1d40873 + AuditReaderPoolColumn2752 at bramcohen/astra-w20-census 0d9e43ae8 (conditional) |
| 4.6.2.1 | Compute P.mask and P.fixedTable at genuine coefficient, salt and seed addresses | 4.6.2 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §9 at df1d40873 + AuditReaderPoolColumn2752 at bramcohen/astra-w20-census 0d9e43ae8 (conditional) |
| 4.6.2.1.1 | Check each family value and the exclusion of nonseed prescriptions at the actual addresses | 4.6.2.1 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §9 at df1d40873 + AuditReaderPoolColumn2752 at bramcohen/astra-w20-census 0d9e43ae8 (conditional) |
| 4.6.2.2 | Read back every other prescribed value from placeT | 4.6.2 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §9 at df1d40873 + AuditReaderPoolColumn2752 at bramcohen/astra-w20-census 0d9e43ae8 (conditional) |
| 4.6.2.2.1 | Check the gate and deep prescriptions on all packet classes after rebase | 4.6.2.2 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §9 at df1d40873 + AuditReaderPoolColumn2752 at bramcohen/astra-w20-census 0d9e43ae8 (conditional) |
| 4.6.2.2.2 | Verify the placeT fixed point at the actual installed table | 4.6.2.2 | 4 | astra-w21 | high | M | ReaderPoolLaw2752 §9 at df1d40873 + AuditReaderPoolColumn2752 at bramcohen/astra-w20-census 0d9e43ae8 (conditional) |
| 4.6.2.3 | All remaining coordinates read the same free input z | 4.6.2 | 4 | astra-w21 | med | M | ReaderPoolLaw2752 §9 at df1d40873 + AuditReaderPoolColumn2752 at bramcohen/astra-w20-census 0d9e43ae8 (conditional) |
| 4.6.2.3.1 | Evaluate the free case of refill against the template mask | 4.6.2.3 | 5 | astra-w21 | med | M | SignLogInstalledGridCapacity2752 Template.overlay_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3 | ColumnLaw.prescribed bounds eligible cylinder demand by unrestricted supply | 4.6 | 5 | astra-w21 | low | S | SignLogInstalledGridColumn2752 ColumnLaw.prescribed (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.1 | Compute cylinder_count with auxiliary type Unit by summing matching fixed words times the free multiplicity | 4.6.3 | 5 | astra-w21 | low | S | SignLogInstalledGridCapacity2752 cylinder_count (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.2 | Drop the unit coordinate and eligibility proof, recovering both by subsingleton equality | 4.6.3 | 5 | astra-w21 | low | S | SignLogInstalledGridColumn2752 ColumnLaw.prescribed (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.3 | Compute fixed supply via supply_eq at each target secret, coin and table | 4.6.3 | 5 | astra-w21 | low | S | SignLogInstalledGridCapacity2752 supply_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.3.1 | recover_install forces the unique gathered raw array at the genuine requests | 4.6.3.3 | 5 | astra-w21 | low | S | SignLogInstalledGridCapacity2752 supply_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.3.1.1 | Evaluate installation on the request image and on its complement separately | 4.6.3.3.1 | 5 | astra-w21 | low | S | SignLogInstalledGridCapacity2752 supply_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.3.2 | source_count multiplies raw ticket, coin ticket and spare multiplicities by the number of overwritten original values | 4.6.3.3 | 5 | astra-w21 | low | S | SignLogInstalledGridCapacity2752 supply_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.3.2.1 | Count all functions from the overwritten domain into the word type | 4.6.3.3.2 | 5 | astra-w21 | low | S | SignLogInstalledGridCapacity2752 supply_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.4 | Compute demand per eligible row via weight_eq | 4.6.3 | 5 | astra-w21 | low | S | SignLogInstalledGridCapacity2752 weight_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.4.1 | A disagreement at a nonfree index gives zero compatible completions | 4.6.3.4 | 5 | astra-w21 | low | S | SignLogInstalledGridCapacity2752 weight_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.4.2 | Otherwise restrict the filler to nonfree indices and invert by supplying y on every free index | 4.6.3.4 | 5 | astra-w21 | low | S | SignLogInstalledGridCapacity2752 weight_eq (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.5 | Recover the room_of_fixed balance inequality by summing eligible cylinders before reordering any column | 4.6.3 | 3 | astra-w21 | med | S | SignLogInstalledGridSource2752 §6 count equations (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.5.1 | Multiply the eligible coin/table probability by the row cardinality and M^d, giving weight M^(d−card N) on each compatible row | 4.6.3.5 | 3 | astra-w21 | low | S | SignLogInstalledGridSource2752 §6 count equations (bramcohen/astra-w21-measure 113930c70) |
| 4.6.3.5.2 | Bound the eligible count by the full count in 4.6.1 by dropping the eligibility indicator | 4.6.3.5 | 3 | astra-w21 | low | S | SignLogInstalledGridSource2752 §6 count equations (bramcohen/astra-w21-measure 113930c70) |
| 4.6.4 | ColumnLaw.room extends the prescribed bound to every suffix length | 4.6 | 5 | astra-w21 | low | S | SignLogInstalledGridColumn2752 ColumnLaw.room + SignLogInstalledGridCapacity2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.6.4.1 | Multiply both counts by the same tape cardinality and cancel the uniform table factor | 4.6.4 | 5 | astra-w21 | low | S | SignLogInstalledGridColumn2752 ColumnLaw.room + SignLogInstalledGridCapacity2752 (bramcohen/astra-w21-measure 113930c70) |
| 4.6.5 | Overlay resampling preserves each eligible coin/table mass given single-free-word stability | 4.6 | 4 | astra-w21 | med | S | NonceCylinder2752 at bramcohen/astra-w22-nonce 7a6489a3d |
| 4.6.5.1 | Compute the involution by swapping the same free words twice | 4.6.5 | 4 | astra-w21 | low | S | NonceCylinder2752 at bramcohen/astra-w22-nonce 7a6489a3d |
| 4.6.5.2 | Sum each pair orbit with its preserved mass and count the unconstrained second table | 4.6.5 | 4 | astra-w21 | low | S | NonceCylinder2752 at bramcohen/astra-w22-nonce 7a6489a3d |
| 4.6.5.3 | Compare assignments within the final mask cylinder, preserving eligibility and all additional recorded sets | 4.6.5 | 1 | astra-w21 | high | M | NonceCylinder2752 at bramcohen/astra-w22-nonce 7a6489a3d + ReaderPhysicalSupport2752 |
| 4.6.5.3.1 | Establish constant E on the initial cylinder before selecting active records | 4.6.5.3 | 1 | astra-w21 | high | M | NonceCylinder2752 at bramcohen/astra-w22-nonce 7a6489a3d + ReaderPhysicalSupport2752 |
| 4.6.5.3.2 | Compare support sets by the shared present ranks of eligible readings | 4.6.5.3 | 1 | astra-w21 | high | M | NonceCylinder2752 at bramcohen/astra-w22-nonce 7a6489a3d + ReaderPhysicalSupport2752 |
| 4.6.5.3.3 | Recover inactive vectors including duplicate failures from the retained tuple | 4.6.5.3 | 1 | astra-w21 | high | M | NonceCylinder2752 at bramcohen/astra-w22-nonce 7a6489a3d + ReaderPhysicalSupport2752 |

## 5. Nonce, injection and verifier release

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 5 | Instantiate the nonce, service and verifier inputs of installedPath2752_place_pop for the switched programs | 1.1 | 1 | astra-w22 | high | L | ReaderGridPPop2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1 | Construct one finite installed population carrying the reader charges | 5 | 1 | astra-w22 | high | L | ReaderGridPPop2752.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPopulationGates2752.md (main 9b5586cc3) |
| 5.1.1 | ReaderGridPPop2752.installedPath2752_place_pop combines the supplied hypotheses | 5.1 | 6 | astra-w22 | low | S | ReaderGridPPop2752.lean (main 9b5586cc3) |
| 5.1.2 | Migrate readerPopulation to the support selector under its two new trial premises | 5.1 | 3 | astra-w22 | med | M | Uniform2752NonceReaderPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.1.2.1 | PopulationScope.domain includes bank sites, trial sites and the message pair image | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.2 | Sampling.scope restricts the projection to that domain | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.3 | T.Represents keys for the concrete installed basis | 5.1.2 | 5 | astra-w22 | low | S | ReaderMeasureRep2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.3.1 | Identify every installed coordinate with its indexed table entry | 5.1.2.3 | 3 | astra-w22 | med | M | ReaderMeasureSpace2752.lean, ReaderMeasureSpace2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.3.2 | Supply finite Z and R, nonempty R and decidable equality on J | 5.1.2.3 | 1 | astra-w22 | low | S | ReaderMeasureRep2752.lean, Uniform2752NonceReaderPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.4 | PoolReadout.index retains two key halves, raw and coin tickets, extras and remaining coordinates | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5 | Sampling.fillFallback completes fibres assuming Room | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.1 | roomOfColumn specializes ColumnLaw.room for the chosen rows under 5.1.2.6 | 5.1.2.5 | 5 | astra-w22 | low | S | Uniform2752NoncePoolComplete.lean, SignLogInstalledGridColumn2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.1.1 | ColumnLaw.prescribed embeds usable cylinders into the full sample fibre | 5.1.2.5.1 | 5 | astra-w22 | low | S | SignLogInstalledGridColumn2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.1.2 | fillFallback partitions leftover capacity separately for each key pair | 5.1.2.5.1 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean, SignLogInstalledGridTemplate2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.2 | Template.poolIndex retains the population equivalence | 5.1.2.5 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.5.3 | Draw.free on the declared fibres gives the free coordinates | 5.1.2.5 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.6 | Realize 4.6 jointly with the tag-dependent service and actual selectedRows mask | 5.1.2 | 1 | astra-w22 | high | L | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d) |
| 5.1.2.6.1 | Compare full unfiltered coin and table fibres under the complete forward experiment of §4.6 | 5.1.2.6 | 4 | astra-w22 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure e45f27d39), NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c) |
| 5.1.2.6.1.1 | Integrate downstream decorations before applying a prior-dependent permutation of each whole block | 5.1.2.6.1 | 4 | astra-w21 | low | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure e45f27d39), NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c) |
| 5.1.2.6.1.2 | Recover the prescribed chain and normalized key packets by chronological rank permutations | 5.1.2.6.1 | 4 | astra-w21 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure e45f27d39), NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c) |
| 5.1.2.6.1.3 | Split each seed with a dummy and sum out conditional lifts on positive label fibres | 5.1.2.6.1 | 4 | astra-w21 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure e45f27d39), NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c) |
| 5.1.2.6.1.4 | Rebase the owner block given matching pair identifications | 5.1.2.6.1 | 4 | astra-w21 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure e45f27d39), NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c) |
| 5.1.2.6.1.5 | Apply raw_ev at every fixed start array using joined, then combine starts with independent high words | 5.1.2.6.1 | 4 | astra-w21 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure e45f27d39), NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c) |
| 5.1.2.6.1.6 | Count all compatible tables at fixed raw with probability M^(r−d) and pull back by the coin-preserving permutation | 5.1.2.6.1 | 4 | astra-w21 | low | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure e45f27d39), NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c) |
| 5.1.2.6.2 | Check live_eq from 4.6.2 on the enlarged recorded and fixed sets | 5.1.2.6 | 1 | astra-w22 | high | M | NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.6.2.1 | For the physical column after genuine overwrites, single-word mass stability implies full mask stability | 5.1.2.6.2 | 4 | astra-w22 | low | S | NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.6.2.2 | Change variables by the overlay involution and add back the ineligible atoms | 5.1.2.6.2 | 4 | astra-w22 | low | S | NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.6.2.3 | At fixed eligibility use intersection agreement to preserve the entire successful support set | 5.1.2.6.2 | 4 | astra-w22 | low | S | NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.6.2.4 | Preserve picks by factoring selection through the support set, with inactiveVector on inactive places | 5.1.2.6.2 | 4 | astra-w22 | low | S | NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.6.2.5 | At fixed raw and generated seeds prove Eligible unchanged under a free change holding the prescribed upper, direct and deep values | 5.1.2.6.2 | 3 | astra-w22 | med | S | ReaderPhysicalEligible2752.md (bramcohen/astra-w19-supplier 3756a6acb), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 4aec33dc0) |
| 5.1.2.6.2.6 | Prove equality on all present active reads including half inputs from the actual retained record | 5.1.2.6.2 | 1 | astra-w22 | high | M | NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.6.2.7 | Preserve remaining visits, fixed addresses and release determinants on a reduced record | 5.1.2.6.2 | 1 | astra-w22 | high | M | NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.6.2.8 | Verify the physical conditional mass comparison after summing out auxiliary choices | 5.1.2.6.2 | 1 | astra-w22 | high | L | NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.6.2.9 | Pin Direct in recorded and fixed, subtract precisely those addresses from the free set | 5.1.2.6.2 | 3 | astra-w22 | med | S | NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.1.2.6.2.9.1 | Carry both disjuncts from directRow through returnSource and actual compiled rows | 5.1.2.6.2.9 | 3 | astra-w22 | low | S | NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.1.2.6.2.9.2 | Use gate disjointness and unchanged decoders to compare the four prescriptions | 5.1.2.6.2.9 | 3 | astra-w22 | med | S | NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.1.2.6.2.9.3 | Sum stable masses over old masks with the same difference from Direct | 5.1.2.6.2.9 | 3 | astra-w22 | low | S | NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.1.2.6.2.9.4 | Reject monotonicity from marginal Room alone by the two-bit parity example | 5.1.2.6.2.9 | 3 | astra-w22 | low | S | NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.1.2.6.2.10 | Check fixed outside the base free mask via genuine forms and prescribed nonfree reads | 5.1.2.6.2 | 4 | astra-w22 | med | S | SignLogInstalledGridGenuine2752.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPoolLaw2752.md (bramcohen/astra-w21-measure e45f27d39), NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c) |
| 5.1.2.6.3 | Reject pointwise identification of independent Pool and tag coordinates by the two-bit test | 5.1.2.6 | 2 | astra-w22 | high | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.1.2.6.4 | Construct a joint producer for Pool raw coefficients, ordinary background and tag data | 5.1.2.6 | 1 | astra-w22 | high | L | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa) |
| 5.1.2.6.4.1 | Couple the coordinates conditional on the ordinary table marginal and the fixed-ticket usability law | 5.1.2.6.4 | 3 | astra-w22 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa) |
| 5.1.2.6.4.1.1 | Clear denominators by one positive N and partition Fin N within each ordinary fibre | 5.1.2.6.4.1 | 3 | astra-w22 | low | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa) |
| 5.1.2.6.4.1.2 | Sum unused ticket and prefix factors to recover the joint decoded law | 5.1.2.6.4.1 | 3 | astra-w22 | low | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa) |
| 5.1.2.6.4.1.3 | Match old and fresh eligibility fibres at fixed raw and coin tickets for both statuses | 5.1.2.6.4.1 | 3 | astra-w22 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa) |
| 5.1.2.6.4.1.4 | Extend the permutation by identity on independent prefix, suffix and free table | 5.1.2.6.4.1 | 3 | astra-w22 | low | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa) |
| 5.1.2.6.4.2 | Transport both counts by the same permutation assuming local cylinder and issued-image premises | 5.1.2.6.4 | 3 | astra-w22 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 7f1c3d00fa), NonceCylinder2752.md (bramcohen/astra-w22-nonce 7a6489a3d) |
| 5.1.2.6.4.2.1 | Keep outer readiness and transport inner eligibility in flatten and its inverse | 5.1.2.6.4.2 | 4 | astra-w22 | med | S | NonceTransportAudit2752.md (bramcohen/astra-w22-nonce 0273e681c), PoolTransport2752.md (bramcohen/astra-w23-census d652d06dd) |
| 5.1.2.6.4.2.2 | Pull the whole prepared datum back at π, including tab in every ordinary hash | 5.1.2.6.4.2 | 4 | astra-w22 | med | S | NonceTransportAudit2752.md (bramcohen/astra-w22-nonce 0273e681c), TransportedMember2752.md (bramcohen/astra-w23-census d652d06dd) |
| 5.1.2.6.4.2.3 | Count the common member and suffix fibres with the same permutation for all keys | 5.1.2.6.4.2 | 4 | astra-w22 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 4aec33dc0), NonceServiceAudit2752.md (bramcohen/astra-w22-nonce e1125ad38) |
| 5.1.2.6.4.2.4 | Split spare and exchange on the local intersection, keeping the full suffix independent | 5.1.2.6.4.2 | 4 | astra-w22 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 4aec33dc0), NonceServiceAudit2752.md (bramcohen/astra-w22-nonce e1125ad38) |
| 5.1.2.6.4.2.5 | Preserve reference packets, optional scan and root cells under prescribed agreement | 5.1.2.6.4.2 | 4 | astra-w22 | med | S | ReaderPoolLaw2752.md (bramcohen/astra-w21-measure 4aec33dc0), NonceServiceAudit2752.md (bramcohen/astra-w22-nonce e1125ad38) |
| 5.1.2.6.4.2.6 | Bound the actual payment by the calm service bill including the grant history and unmatched replies | 5.1.2.6.4.2 | 1 | astra-w22 | high | L | Uniform2752ReaderCoverage.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceServiceAudit2752.md (bramcohen/astra-w22-nonce e1125ad38) |
| 5.1.2.6.4.2.6.1 | Reject global reply equality from record by the singleton default-ticket example | 5.1.2.6.4.2.6 | 3 | astra-w22 | low | S | Uniform2752ReaderCoverage.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceServiceAudit2752.md (bramcohen/astra-w22-nonce e1125ad38) |
| 5.1.2.6.4.2.6.2 | Split the strong service equality test into miss and hit equations after packing | 5.1.2.6.4.2.6 | 3 | astra-w22 | low | S | Uniform2752ReaderCoverage.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceServiceAudit2752.md (bramcohen/astra-w22-nonce e1125ad38) |
| 5.1.2.6.4.2.6.3 | Establish the miss and hit equations or prove the comparison just on observed histories | 5.1.2.6.4.2.6 | 1 | astra-w22 | high | L | Uniform2752ReaderCoverage.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceServiceAudit2752.md (bramcohen/astra-w22-nonce e1125ad38) |
| 5.1.2.7 | SignedRow.poolRows supplies rows and BaseRules under the bank bound | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NoncePoolFields.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.1 | installedRaw recovers Gen from lastKeeps and Ordinary.installed_raw | 5.1.2.7 | 5 | astra-w22 | low | S | Uniform2752NoncePoolRaw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.2 | memberRaw transports the same raw table into each member | 5.1.2.7 | 5 | astra-w22 | low | S | Uniform2752NoncePoolRaw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3 | Instantiate BaseRules and SignedRow for each member | 5.1.2.7 | 1 | astra-w22 | med | M | Uniform2752NoncePoolFields.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3.1 | Fix profile with the shared menu law | 5.1.2.7.3 | 1 | astra-w22 | med | M | Uniform2752NoncePoolFields.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3.2 | Identify cap with the retained prefix | 5.1.2.7.3 | 1 | astra-w22 | med | M | Uniform2752NoncePoolFields.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3.3 | Identify release with the grant chronology in 5.8 | 5.1.2.7.3 | 1 | astra-w22 | med | M | Uniform2752NoncePoolFields.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.7.3.4 | Check hb on the chosen basis | 5.1.2.7.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.8 | Construct LiveData at the final rows from visits, common fields and paired Controls | 5.1.2 | 3 | astra-w22 | med | S | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.8.1 | Supply paired Controls via 2.1.6 at distinct retained places | 5.1.2.8 | 1 | astra-w19 | high | L | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.8.1.1 | Use the actual member after b,u to specialize the one-sided comparison | 5.1.2.8.1 | 3 | astra-w19 | med | S | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.1.2.8.2 | Obtain EligibleOffer from the bankOffer return at the direct rows with actual Installed premises | 5.1.2.8 | 3 | astra-w22 | med | S | ReaderPhysicalEligible2752.md (bramcohen/astra-w19-supplier 3756a6acb), NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.1.2.8.2.1 | Convert EligibleOffer to OnSupport using shot_iff and inactiveVector | 5.1.2.8.2 | 3 | astra-w22 | low | S | ReaderPhysicalEligible2752.md (bramcohen/astra-w19-supplier 3756a6acb), NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.1.2.8.2.2 | Use the returned payment fields, DirectGate.Fixed, CoeffAt, Scheduled and genuine U equality to prove Eligible | 5.1.2.8.2 | 3 | astra-w22 | med | S | ReaderPhysicalEligible2752.md (bramcohen/astra-w19-supplier 3756a6acb), NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.1.2.8.2.3 | Rewrite label data after extract without transporting the witness choice | 5.1.2.8.2 | 3 | astra-w22 | low | S | ReaderPhysicalEligible2752.md (bramcohen/astra-w19-supplier 3756a6acb), NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.1.2.8.3 | Re-establish Room and the joint law for the changed menu at 4.6 | 5.1.2.8 | 1 | astra-w22 | high | L | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7), ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.2.8.4 | Re-establish SupplierEvidence for the reference source fixed at each member | 5.1.2.8 | 1 | astra-w22 | high | L | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9 | Specialize vectorPopulation using liveSource and the two new trial premises | 5.1.2 | 3 | astra-w22 | med | S | Uniform2752NonceVectorCount.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.1.2.9.1 | Quantify eligibility and control after completePopulation chooses b and u | 5.1.2.9 | 3 | astra-w22 | med | S | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9.2 | Specialize the new trial premises at scanInput and use scanOfMembers | 5.1.2.9 | 3 | astra-w22 | low | S | Uniform2752NonceTopInstalled.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9.3 | Specialize the premises at returnInput and use returnPrior for these rows | 5.1.2.9 | 3 | astra-w22 | low | S | Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9.4 | PoolReadout.split, identity, shuffle and seed give the PM coordinates | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.5 | PoolReadout.cover proves coverage for each site | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.6 | destinationAt identifies the transported lastTableAt | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.7 | secretAt gives keyAt for the two halves | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.8 | commonCoins proves coins agree for two rows of equal base | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.9.9 | Retain the common raw, release, profile and cap equalities as LiveData.fields | 5.1.2.9 | 3 | astra-w22 | low | S | Uniform2752NoncePoolFields.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.1.2.9.10 | Supply LiveData.control by pairing Controls with the separate hidden comparison | 5.1.2.9 | 3 | astra-w22 | low | S | Uniform2752NonceLiveSource.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.1.2.9.11 | unusableMass supplies the size input at lostMass | 5.1.2.9 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.10 | ReaderInputs converts aggregate I to hI_pop with auxiliary Kc | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceReaderInputs.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.11 | ReaderAllowance proves hKb per row by expanding auxiliary Kc | 5.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceAllowance.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.11.1 | Compute 26 × 119808 = 3115008 for the unusable allowance | 5.1.2.11 | 2 | astra-w22 | low | S | Uniform2752NonceAllowance.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.2.11.2 | Identify star and M in the count with the installed per-row charges | 5.1.2.11 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.3 | unusableMass derives hε via Sampling.carrier_count | 5.1 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.3.1 | Use lostMass as ε on the installed carrier | 5.1.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.4 | Share Δω, dω, tω, xω and G across charge suppliers and both exchanges | 5.1 | 1 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.1 | Prove hΔ for each usable row | 5.1.4 | 5 | astra-w22 | low | S | SignLogInstalledGridTemplate2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.4.2 | Prove hk for each pair of key halves | 5.1.4 | 5 | astra-w22 | low | S | SignLogInstalledGridTemplate2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.1.4.3 | Match hD0 and eD to the Q charge supplier | 5.1.4 | 1 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.3.1 | hD0 retains one HitDQ summand from the witness | 5.1.4.3 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.3.2 | eD sums the DQ charges over the common installed population | 5.1.4.3 | 1 | astra-w22 | med | L | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.4 | Match hM and eM to the middle supplier | 5.1.4 | 1 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.4.1 | hM retains one HitMid summand from the witness | 5.1.4.4 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.4.2 | eM sums the middle charges over the same population | 5.1.4.4 | 1 | astra-w22 | high | L | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.5 | Match hA and eA to the upper supplier | 5.1.4 | 1 | astra-w22 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.5.1 | hA retains one HitUp summand from the witness | 5.1.4.5 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.5.2 | eA sums the upper charges over the same population | 5.1.4.5 | 1 | astra-w22 | high | L | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539) |
| 5.1.4.6 | Match hJ to the stopped state count | 5.1.4 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.7 | Derive d0 for D0 | 5.1.4 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.8 | Derive m0 for M | 5.1.4 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.9 | Derive a0 for A | 5.1.4 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.10 | Derive z0 for Z | 5.1.4 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.11 | Derive j0 for Jx | 5.1.4 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.12 | Transport budget to the same T and star given per-position payments and liveJ agreement | 5.1.4 | 4 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.12.1 | Identify liveJ with Jx in each usable column on the common kind sequence | 5.1.4.12 | 1 | astra-w22 | med | M | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.12.2 | Supply active fees, inactive nonnegativity and total on that sequence | 5.1.4.12 | 1 | astra-w22 | med | M | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.1.4.12.3 | Supply fee nonnegativity off usability | 5.1.4.12 | 1 | astra-w22 | low | S | NonceColumnAudit2752.md (bramcohen/astra-w22-nonce e10bcd73c), RowCharges2752.md (bramcohen/astra-w23-census 279e229b6) |
| 5.2 | Install the capped launch on every usable trial | 5 | 1 | astra-w22 | med | L | ReaderWriterLaunch2752.lean, R9aWriter2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1 | ReaderWriterLaunch2752.Trial provides x1, hX, fits and hIL | 5.2 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.1 | x1 follows from the win indicator | 5.2.1 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.2 | hX retains successful execution off failure | 5.2.1 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.3 | fits bounds every sign before the terminal call | 5.2.1 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.4 | hIL places the first inactive launch in I | 5.2.1 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.5 | Use programs = machinePrograms SignerLog.sub in Trial | 5.2.1 | 5 | astra-w22 | low | S | Uniform2752NonceTopInstalled.lean, ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.6 | Match the Q−2 raw cap to N = Q−6 and compiled padding | 5.2.1 | 5 | astra-w22 | low | S | R9aWriter2752.md, ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.1.7 | Transfer the unrestricted launch via OnDraw and scopeWalk, keeping Active and Fits fixed | 5.2.1 | 4 | astra-w22 | low | S | Uniform2752NonceDraw.lean, Uniform2752NonceScope.lean (bramcohen/astra-w22-nonce 16bdc0301), TrialScope2752.md (bramcohen/astra-w23-census 885d0aea0), NonceScopeAudit2752.md (bramcohen/astra-w22-nonce e2ebd2d52) |
| 5.2.1.7.1 | Identify the two oracles on D by lastTable and extend on the usable row | 5.2.1.7 | 4 | astra-w22 | low | S | Uniform2752NonceDraw.lean, Uniform2752NonceScope.lean (bramcohen/astra-w22-nonce 16bdc0301), TrialScope2752.md (bramcohen/astra-w23-census 885d0aea0), NonceScopeAudit2752.md (bramcohen/astra-w22-nonce e2ebd2d52) |
| 5.2.1.7.2 | Rewrite real under the launch existential and apply Trial.hIL | 5.2.1.7 | 4 | astra-w22 | low | S | Uniform2752NonceDraw.lean, Uniform2752NonceScope.lean (bramcohen/astra-w22-nonce 16bdc0301), TrialScope2752.md (bramcohen/astra-w23-census 885d0aea0), NonceScopeAudit2752.md (bramcohen/astra-w22-nonce e2ebd2d52) |
| 5.2.2 | scanOfMembers proves scanAt for scanRows including default top on failure | 5.2 | 5 | astra-w22 | med | S | Uniform2752NonceTopInstalled.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.2.1 | Keygen.Local.run preserves the key on fallback | 5.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceKeygen.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.2.2 | activeTop excludes the default pair at a retained successful sign | 5.2.2 | 5 | astra-w22 | low | S | ReaderInstalledRunGrid2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.2.3 | TopReplay.optional enumerates the leaf schedule and coefficients | 5.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceTopOptional.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.2.4 | scanOptional and scanOfMembers classify upper reads without prior success | 5.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceTopInstalled.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.3 | Derive lastWriter under matched PriorEvidence and OnDraw at each usable row | 5.2 | 4 | astra-w22 | med | S | NonceSelectedAudit2752.md (bramcohen/astra-w22-nonce e3fd833da), SelectedWriter2752.md (bramcohen/astra-w23-census fc7e4a088) |
| 5.2.3.1 | Identify the actual retained successful call and Clear and First witnesses | 5.2.3 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.3.2 | Recover its entire returned record using 5.6 and 5.7 | 5.2.3 | 3 | astra-w22 | high | L | ReaderLaunchWitness2752.md, R9aWriter2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.3.3 | Apply lastWriter under Inputs to exclude Diff | 5.2.3 | 5 | astra-w22 | low | S | ReaderWriterActive2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.2.3.4 | Transfer exclusion of Diff to the unrestricted grid oracle at an agreed prefix | 5.2.3 | 4 | astra-w22 | low | S | Uniform2752NonceScope.lean (bramcohen/astra-w22-nonce 16bdc0301), TrialScope2752.md (bramcohen/astra-w23-census 885d0aea0), NonceScopeAudit2752.md (bramcohen/astra-w22-nonce e2ebd2d52) |
| 5.2.3.4.1 | Transport scopeWalk coverage to Run using trial agreement at the given index | 5.2.3.4 | 4 | astra-w22 | low | S | Uniform2752NonceScope.lean (bramcohen/astra-w22-nonce 16bdc0301), TrialScope2752.md (bramcohen/astra-w23-census 885d0aea0), NonceScopeAudit2752.md (bramcohen/astra-w22-nonce e2ebd2d52) |
| 5.2.3.4.2 | Apply scopeStep at Run before rewriting follow inside Diff | 5.2.3.4 | 4 | astra-w22 | low | S | Uniform2752NonceScope.lean (bramcohen/astra-w22-nonce 16bdc0301), TrialScope2752.md (bramcohen/astra-w23-census 885d0aea0), NonceScopeAudit2752.md (bramcohen/astra-w22-nonce e2ebd2d52) |
| 5.2.3.5 | Rewrite current agreement before expanding successor agreement into exclusion of Diff | 5.2.3 | 4 | astra-w22 | low | S | NonceSelectedAudit2752.md (bramcohen/astra-w22-nonce e3fd833da), SelectedWriter2752.md (bramcohen/astra-w23-census fc7e4a088) |
| 5.2.3.6 | Use the some selector at returnRows, with both agreements at the matched member | 5.2.3 | 4 | astra-w22 | med | S | MatchedPrior2752.md (bramcohen/astra-w23-census 60a668c83), NoncePriorAudit2752.md (bramcohen/astra-w22-nonce 569da5f32) |
| 5.2.3.6.1 | Commute the selector and packed rows update past scan and compilation before atHash | 5.2.3.6 | 4 | astra-w22 | low | S | MatchedPrior2752.md (bramcohen/astra-w23-census 60a668c83), NoncePriorAudit2752.md (bramcohen/astra-w22-nonce 569da5f32) |
| 5.2.3.6.2 | Choose indexAt on the installed family and use activeTop to obtain fitted | 5.2.3.6 | 4 | astra-w22 | low | S | MatchedPrior2752.md (bramcohen/astra-w23-census 60a668c83), NoncePriorAudit2752.md (bramcohen/astra-w22-nonce 569da5f32) |
| 5.2.3.6.3 | Transport the entire returns relation and apply Source.prior | 5.2.3.6 | 4 | astra-w22 | low | S | MatchedPrior2752.md (bramcohen/astra-w23-census 60a668c83), NoncePriorAudit2752.md (bramcohen/astra-w22-nonce 569da5f32) |
| 5.3 | Place launch markers on the PM projection given 5.1.2 and 5.6 | 5 | 5 | astra-w22 | med | S | Uniform2752NonceRunPopulation.lean, Uniform2752NonceRunGrid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.1 | Count.Grid.physical transfers count bounds to places | 5.3 | 5 | astra-w22 | low | S | Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2 | Supply RunGrid fields from the installed exchange | 5.3 | 5 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceRunGrid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.1 | Identify hash on the completed table | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceRunGrid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.2 | Identify common retained data on every fibre | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceCacheGrid.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.2.1 | Compare sk in two completions of one retained projection | 5.3.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceCacheGrid.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.2.2 | Compare tree in the two completions via common coins | 5.3.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceCacheGrid.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.2.3 | Compare N in the two completions | 5.3.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceCacheGrid.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.3 | Identify pay with the actual ordered payments | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceIssuedPay.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.3.1 | Compute point2752.h = 197 | 5.3.2.3 | 2 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceIssuedPay.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.3.2 | Compute point2752.T = 75723 | 5.3.2.3 | 2 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceIssuedPay.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.3.3 | installedPay turns Clear into PaySupport at the chosen sign | 5.3.2.3 | 5 | astra-w22 | low | S | Uniform2752NonceRecipe.lean, Uniform2752NonceIssuedPay.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4 | Identify gate predicates on all genuine packets | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.1 | sourceRow uses Traced and off to exclude an unusable witness | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.2 | Supply QuarterGate.service at the witness tape | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.3 | Supply event by unfolding InputEvent and OtherEvent | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.4 | Identify Q.isQ with isQuarter for shape | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.5 | Supply apart from FamDisj | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.6 | Choose L and prove layout on every genuine ring | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.7 | Match pair.zeros to siteZeros | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.4.8 | Exclude releasedAt through the stop for hidden | 5.3.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceSourceRow.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5 | Supply OnDraw on usable rows and choose loc on queries | 5.3.2 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.1 | Identify OnDraw.size with Q−6 | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.2 | Identify seed with key i j | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.3 | Identify hash with the extension of lastTable | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.4 | Identify service with the installed grid service | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.5 | Identify tree with the member tree | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.6 | Identify labels with the member labels | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.7 | Identify event with gridIEP | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.5.8 | Prove domain by covering rawScope | 5.3.2.5 | 5 | astra-w22 | low | S | ReaderInstalledCompiled2752.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6 | Build facts from physical prefix and grant witnesses | 5.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.1 | replayRow.point identifies the old and new point | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.2 | Recorded.active characterizes kept at a different place | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceRecorded.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.3 | Recorded.fromRow compares the installed gate with the snapshot | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceRecorded.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.4 | Recorded.toRow compares the snapshot with the installed gate | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceRecorded.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.5 | localFacts.retain transports kept across two snapshots via readTest | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.6 | localFacts.write restricts the usable writer to times below stop | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.7 | localFacts.obs selects a readTest on the recovered view | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.8 | localFacts.source turns a seen source test into an old input | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.2.6.9 | localFacts.target recovers the test on the target away from the decoded middle | 5.3.2.6 | 5 | astra-w22 | low | S | Uniform2752NonceReplayFields.lean, Uniform2752NonceRecipe.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.3 | Split the unconditional destination population as retained base × Vp at each p | 5.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean, Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.3.1 | Construct destEquiv including unusable trials | 5.3.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean, Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.3.2 | Prove splitP by erasing exactly the genuine quarter packets | 5.3.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean, Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.3.3 | Transport the PM marginal without conditioning on usability | 5.3.3 | 5 | astra-w22 | low | S | Uniform2752NoncePoolIndex.lean, Uniform2752NoncePoolReadout.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.4 | Cover I by bad or a marked clearIssue with a repeat | 5.3 | 5 | astra-w22 | low | S | Uniform2752NonceSource.lean, Uniform2752NonceRunPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.4.1 | Select the first offending launch and its place | 5.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceSource.lean, Uniform2752NonceRunPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.4.2 | Expose the retained projection witness for the marker | 5.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceSource.lean, Uniform2752NonceRunPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.3.4.3 | Show the observed repeat evaluates on the actual Vp | 5.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceSource.lean, Uniform2752NonceRunPopulation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4 | Bound nonce repeats on each marked fibre and price the global exception | 5 | 5 | astra-w22 | med | S | Uniform2752NonceCounted.lean, Uniform2752NonceCatalog.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1 | catalogRare gives exceptional fraction at most 2^(-1500) | 5.4 | 5 | astra-w22 | low | S | Uniform2752NonceCatalog.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1 | Comparison.price splits heavy, crowded and clipped failures | 5.4.1 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1 | Bound heavy preimages by backward row exposure | 5.4.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.1 | Erase the current row while retaining the prior target set | 5.4.1.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.1.1 | Check disjoint row addresses in each ordered path | 5.4.1.1.1.1 | 5 | astra-w22 | low | S | Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.2 | Iterate the exponential moment for the inverse image size | 5.4.1.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.2.1 | Compute the one-step coefficient bound 1 + 2^(-56) | 5.4.1.1.1.2 | 2 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.1.2.2 | preimageTail bounds the last exponent for k ≤ 15 | 5.4.1.1.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceReverse.lean, Uniform2752NonceTails.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.2 | Bound bucket occupancy above 2048 | 5.4.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceRow.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.2.1 | Specialize the row moment to a singleton output | 5.4.1.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceRow.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.2.2 | Compute the occupancy threshold from the atom bound | 5.4.1.1.2 | 2 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceRow.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3 | clippedTail bounds the fluctuation of the clipped shared-row comparison | 5.4.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceExposure.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.1 | Off-diagonal mean is at most 63 fee / 64 | 5.4.1.1.3 | 5 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceDiagonal.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.1.1 | pairPrice uses the two-coordinate estimate for distinct inputs | 5.4.1.1.3.1 | 5 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceDiagonal.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.1.2 | Diagonal term is zero by definition | 5.4.1.1.3.1 | 2 | astra-w22 | low | S | Uniform2752NonceRowBound.lean, Uniform2752NonceDiagonal.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.2 | Clip both bucket masses before diagonal subtraction | 5.4.1.1.3 | 5 | astra-w22 | low | S | Uniform2752NonceClip.lean, Uniform2752NonceRowBound.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.2.1 | Compute cap as 2048 × 2^20 × fee | 5.4.1.1.3.2 | 2 | astra-w22 | low | S | Uniform2752NonceClip.lean, Uniform2752NonceRowBound.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.2.2 | Show clipping is inactive for light vectors on uncrowded rows | 5.4.1.1.3.2 | 5 | astra-w22 | low | S | Uniform2752NonceClip.lean, Uniform2752NonceRowBound.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.3 | Bound the change after exposing one coordinate and sum the squares | 5.4.1.1.3 | 5 | astra-w22 | low | S | Uniform2752NonceExposure.lean, Uniform2752NonceSplice.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.3.1 | Compare the two affected output buckets | 5.4.1.1.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceExposure.lean, Uniform2752NonceSplice.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.3.3.2 | Apply the prefix moment to the conditional differences | 5.4.1.1.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceExposure.lean, Uniform2752NonceSplice.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4 | Construct the actual Comparison for the selected array | 5.4.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.1 | Prove size for n at most twice the alphabet cardinal | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.2 | Prove depth for both paths of length at most 15 | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.3 | Prove Backward.flat for each projection and read | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.4 | Prove Backward.apart for each earlier read | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.5 | Give injective entry maps from both alphabets into the comparison row | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.6 | Show flat for the final row over the remaining coordinates | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.1.4.7 | Prove earlier by comparing two completions of the final projection | 5.4.1.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceArrayTail.lean, Uniform2752NoncePorts.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.1.2 | Compute 512 × 992 × 512 × 412 ≤ 2^37 and total catalog size ≤ 2^320 | 5.4.1 | 2 | astra-w22 | low | S | Uniform2752NonceCatalog.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2 | allComparisons bounds each ordered first test off the catalog exception | 5.4 | 5 | astra-w22 | low | S | Uniform2752NonceHalfCase.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.1 | Descend a repeated half or quarter to distinct earlier inputs | 5.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceEarliest.lean, Uniform2752NonceOrdered.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.1.1 | Specialize Width.prior and earliest to this owner | 5.4.2.1 | 5 | astra-w22 | low | S | Uniform2752NonceEarliest.lean, Uniform2752NonceOrdered.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.2 | Quarter position zero costs at most one atom | 5.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceQuarterCase.lean, Uniform2752NonceAtom.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.2.1 | Replace the two distinct entries and sum over the projected answer | 5.4.2.2 | 5 | astra-w22 | low | S | Uniform2752NonceQuarterCase.lean, Uniform2752NonceAtom.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.3 | Later steps use the comparison indexed by the two opposite labels | 5.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceHalfCase.lean, Uniform2752NonceCompare.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.3.1 | Fix both opposite labels before replacing the two entries | 5.4.2.3 | 5 | astra-w22 | low | S | Uniform2752NonceHalfCase.lean, Uniform2752NonceCompare.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.3.2 | Apply pairSum in the fixed tuple and then freshness | 5.4.2.3 | 5 | astra-w22 | low | S | Uniform2752NonceHalfCase.lean, Uniform2752NonceCompare.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.2.4 | Sum the ordered sector budgets to at most 119808 tests | 5.4.2 | 2 | astra-w22 | low | S | Uniform2752NonceOrdered.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3 | Grid.countAt and countedPopulation lift the pointwise comparison | 5.4 | 5 | astra-w22 | med | S | Uniform2752NonceCounted.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.1 | UpperWalk.recover and fromColumns reconstruct the pre-exchange menu | 5.4.3 | 5 | astra-w22 | low | S | Uniform2752NoncePreColumn.lean, Uniform2752NonceUpperRows.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.1.1 | MenuSource.build installs the cache and UndoWalk.undoPlaced | 5.4.3.1 | 5 | astra-w22 | low | S | Uniform2752NonceColumnMenu.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.1.2 | Connect the normalized snapshot to the actual cache from 2.2 | 5.4.3.1 | 1 | astra-w22 | med | M | Uniform2752NonceColumnMenu.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.2 | measuredPopulation retains all charged markers | 5.4.3 | 5 | astra-w22 | low | S | Uniform2752NonceMeasured.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3 | Transport examined ranks via LiveData under the physical support predicate | 5.4.3 | 3 | astra-w22 | med | M | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.4.3.3.1 | Use indexDecoded for extract at each decoded slot on the chosen support | 5.4.3.3 | 3 | astra-w22 | med | S | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.2 | InactiveVector reads the untouched leaf vector | 5.4.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceInactiveVector.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3 | Snapshot.realOperands recovers operands from Realized and DeepAllowed | 5.4.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceRealOperands.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.1 | SeedPort ties Frame to actual selected signer rows | 5.4.3.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceSeedPort.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.2 | StoredOperands and QuarterLoads identify the physical loads | 5.4.3.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceStoredOperands.lean, Uniform2752NonceQuarterLoads.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.3 | DeepAddress, DeepReply and DeepClose validate the row recursion | 5.4.3.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceDeepAddress.lean, Uniform2752NonceDeepClose.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.4 | SupplierBlocks supplies actualZeros and machineOfCache | 5.4.3.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceSupplierBlocks.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.3.5 | Instantiate Realized on the successful snapshots from 2.3 | 5.4.3.3.3 | 1 | astra-w22 | med | M | Uniform2752NonceRealOperands.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.4 | ranksOfBlocks derives rank evidence from Block.rankEvidence | 5.4.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceGateRanks.lean, Uniform2752NonceBlockRanks.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.4.1 | atPlaceOffer ties the offered value to reachable paid x | 5.4.3.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceOffered.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.4.2 | atRankValue recovers all eight Fill outputs at the rank | 5.4.3.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceRankFill.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.4.3 | MachineAddress.address decodes the eight little-endian words | 5.4.3.3.4 | 5 | astra-w22 | low | S | Uniform2752NonceMachineAddress.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.5 | Supply ReplayLive, LiveVisits and Examined without imposing equality off path | 5.4.3.3 | 1 | astra-w22 | med | M | ReaderPhysicalFitted2752.md (bramcohen/astra-w19-supplier 70c7e38f6), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.4.3.3.5.1 | Use rankMembers at Signing.menu to recover all present degrees on the fitted vector | 5.4.3.3.5 | 3 | astra-w22 | med | S | ReaderPhysicalFitted2752.md (bramcohen/astra-w19-supplier 70c7e38f6), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.4.3.3.5.2 | Preserve all replayed ring values under firstHash | 5.4.3.3.5 | 3 | astra-w22 | med | S | ReaderPhysicalFitted2752.md (bramcohen/astra-w19-supplier 70c7e38f6), ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.4.3.3.6 | grantTrace.hidden compares grantHide across two owners via memberHide | 5.4.3.3 | 5 | astra-w22 | low | S | Uniform2752NonceGrantSource.lean, Uniform2752NonceGrantHide.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.4.3.3.7 | Select a successful witness by its present ranks and eligibility before installation | 5.4.3.3 | 3 | astra-w22 | med | M | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.7.1 | Construct the presecret non-menu predicate on paid records | 5.4.3.3.7 | 3 | astra-w22 | med | S | ReaderPhysicalEligible2752.md (bramcohen/astra-w19-supplier 3756a6acb) |
| 5.4.3.3.7.2 | Compare two successful runs only on common demands | 5.4.3.3.7 | 1 | astra-w22 | high | L | ReaderPhysicalPreview2752.md (bramcohen/astra-w19-supplier 30f47367e), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.7.3 | Inactive target agrees everywhere so the source witness remains admissible | 5.4.3.3.7 | 3 | astra-w22 | med | S | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.4.3.3.7.4 | Thread the changed success predicate through cache and row construction without changing seeds | 5.4.3.3.7 | 3 | astra-w22 | med | S | ReaderPhysicalMigration2752.md (bramcohen/astra-w19-supplier 72f888ae7) |
| 5.4.3.3.7.5 | Keep the proof of eligibility attached to the chosen paid record before projecting the labels | 5.4.3.3.7 | 3 | astra-w22 | low | S | NonceSupport2752.md (bramcohen/astra-w22-nonce dc05c620f) |
| 5.4.3.3.7.6 | Prove the right success test by reusing the eligible left witness when the right row is inactive | 5.4.3.3.7 | 3 | astra-w22 | low | S | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.5 | Inject marked places and bound service charges under the installed grid hypotheses | 5 | 5 | astra-w22 | med | S | Uniform2752NonceDrawCharge.lean, Uniform2752NonceTransfer.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1 | distinct gives an injection into Fin (2^40) × Fin 15 assuming RealFacts | 5.5 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.1 | trace identifies deleted reads before payment as external queries | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.2 | gateCoverage uses the first unreleased deleted query to force a Q input | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceGate.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.2.1 | QuarterGate.first constructs Physical.FirstAsk when no earlier deletion occurred | 5.5.1.2 | 5 | astra-w22 | low | S | Uniform2752NonceGate.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.3 | grantLocality excludes earlier release before this launch | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.4 | clear excludes inputs before the chosen stop | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.5 | init equates the witness and common real initial states | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.6 | step transports equal states across undeleted reads | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceTransfer.lean, Uniform2752NonceLaunch.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7 | publicLaunch.payment recovers the same place at the witness ordinal | 5.5.1 | 5 | astra-w22 | low | S | Uniform2752NonceLaunch.lean, Uniform2752NoncePayments.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7.1 | Compare the two completions through skips and earlier failed visits | 5.5.1.7 | 5 | astra-w22 | low | S | Uniform2752NonceLaunch.lean, Uniform2752NoncePayments.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7.2 | Preserve the first payment index even if success at that place differs | 5.5.1.7 | 5 | astra-w22 | low | S | Uniform2752NonceLaunch.lean, Uniform2752NoncePayments.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7.3 | Derive the 15 bound only for the capped subrun | 5.5.1.7 | 5 | astra-w22 | low | S | Uniform2752NonceLaunch.lean, Uniform2752NoncePayments.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.1.7.4 | signRoom bounds call index by the residual issue budget of 2^40 | 5.5.1.7 | 5 | astra-w22 | low | S | Uniform2752NonceOrdinal.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2 | paidInputs and ServiceInputs.service instantiate ServiceFacts at each chosen sign | 5.5 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceInputs.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.1 | init gives agreement at zero | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceInputs.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.2 | localRecordRecovery decodes a deleted fresh input at the same place | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceObservation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.2.1 | ServiceInputs.clear excludes before via oldEvent and the no-generation guard | 5.5.2.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceObservation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.2.2 | ServiceInputs.classify gives a middle hit or the after test via observe | 5.5.2.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceObservation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.2.3 | Compare before and after with the observation on the erased snapshot | 5.5.2.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceObservation.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3 | writer transports an earlier sign using lastWriter | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.1 | PriorData.room places stop before the horizon | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.2 | PriorData.first provides a later or equal first payment | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.3 | PriorData.kept transfers earlier retained places | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.4 | priorActive combines reachedSign, transferred prefix and agreement | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.3.5 | Apply PriorData.write at the active earlier sign | 5.5.2.3 | 5 | astra-w22 | low | S | Uniform2752NoncePaidInputs.lean, Uniform2752NonceClassify.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.4 | coupled transports fresh reads without input | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialStep.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.4.1 | Obtain Coupled from OnDraw for this usable trial | 5.5.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceTrialStep.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.4.2 | trialFresh uses the coupling at a fresh query | 5.5.2.4 | 5 | astra-w22 | low | S | Uniform2752NonceTrialStep.lean, Uniform2752NonceDraw.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.5 | other transports remaining instructions | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialStep.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.6 | apart excludes sign and star at one index | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialPaid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.7 | ordinal identifies call numbers from equal sign times | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialService.lean, Uniform2752NonceReached.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.7.1 | reachedNumber transports the real ordinal to the trial time | 5.5.2.7 | 5 | astra-w22 | low | S | Uniform2752NonceTrialService.lean, Uniform2752NonceReached.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.7.2 | Compare two places reaching the same sign time | 5.5.2.7 | 5 | astra-w22 | low | S | Uniform2752NonceTrialService.lean, Uniform2752NonceReached.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.8 | padding exhibits a paid window for each uninterrupted sign | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialPaid.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.2.9 | middle yields mid and a unique decoder on the first divergent hit | 5.5.2 | 5 | astra-w22 | low | S | Uniform2752NonceTrialService.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.3 | NonceSlots charges middle hits or disjoint padded sign intervals | 5.5 | 5 | astra-w22 | low | S | Uniform2752NonceSlots.lean, Uniform2752NonceDrawCharge.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.3.1 | Check 15 ≤ 26 for weakening the capped payment allowance | 5.5.3 | 2 | astra-w22 | low | S | Uniform2752NonceSlots.lean, Uniform2752NonceDrawCharge.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.5.3.2 | Transport the sign windows to the physical 3115008 padding charge | 5.5.3 | 5 | astra-w22 | low | S | Uniform2752NonceSlots.lean, Uniform2752NonceDrawCharge.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6 | Select the prior signing record before revealing the secret | 5 | 1 | astra-w22 | high | L | Uniform2752NonceReturnPrior.lean, Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1 | returnPrior produces the selector from ReturnAgreement and domain coverage | 5.6 | 5 | astra-w22 | low | S | Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.1 | Prove inside for trialSites a Q | 5.6.1 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.2 | Prove messages for every salt and message | 5.6.1 | 5 | astra-w22 | low | S | Uniform2752NoncePoolScope.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.3 | ReturnChoice.record and necessary force all compatible actual returns | 5.6.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnChoice.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4 | returnsOfShots gives Salts and BytesAgree from ShotTransfer and HeadAgreement | 5.6.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.1 | ReturnPicks and ReturnWinner expose a successful chosen visit | 5.6.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnPicks.lean, Uniform2752NonceReturnWinner.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.2 | ReturnBlocked records the failure stage for an earlier paid pick | 5.6.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnBlocked.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.3 | ReturnSingle.notBlocked excludes success at that same stage | 5.6.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSingle.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.4 | transfersOfShots transports the earlier success to contradict the block | 5.6.1.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnTransfer.lean, Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.1.4.5 | Instantiate ShotTransfer for both compatible histories using 5.7.1 | 5.6.1.4 | 1 | astra-w22 | high | L | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.6.1.4.6 | Instantiate the traced replacement of HeadAgreement via 5.7.4 on both produced receipts | 5.6.1.4 | 1 | astra-w22 | high | L | Uniform2752NonceReturnBytes.lean, Uniform2752NonceReturnFields.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2 | Source.fitted supplies Fits for actual retained trials under runMatch | 5.6 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.1 | runMatch attaches the common menu and identifies active | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.2 | Match installed seeds to the source via the attached row | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.3 | activeTop identifies the successful root pair | 5.6.2 | 5 | astra-w22 | low | S | ReaderInstalledRunGrid2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.4 | saltMem and msgMem cover salt and message coordinates | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.5 | drawKeeps supplies Keeps for D | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.6 | installedCoeff supplies CoeffAt on the physical raw table | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceTopInstalled.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.7 | Identify point with point2752 | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.2.8 | Transport SaltAt along equality of the signing salt function | 5.6.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, Uniform2752NonceReturnPrior.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.3 | Pack the issued key at a retained head | 5.6 | 5 | astra-w22 | med | S | Uniform2752NonceReturnPack.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.3.1 | paidPack uses the terminal head | 5.6.3 | 5 | astra-w22 | low | S | Uniform2752NonceReturnPack.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.3.2 | bankPack uses from_result | 5.6.3 | 5 | astra-w22 | low | S | Uniform2752NonceReturnPack.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.6.3.3 | Link the packed record to the prior service reply under ReturnAgreement | 5.6.3 | 5 | astra-w22 | low | S | Uniform2752NonceReturnRelation.lean, ReaderInstalledRunGrid2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7 | Compare two physically compatible trials | 5 | 1 | astra-w22 | high | L | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1 | Transport a normalized shot across secrets | 5.7 | 1 | astra-w22 | high | L | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.1 | normalizedShot converts an arbitrary salt success to a firstPaid shot | 5.7.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.1.1 | retainedIndexed selects the retained singleton | 5.7.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.1.2 | off_agree identifies the normalized result | 5.7.1.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.2 | Transport successful owner replay across secrets via 2.4 and 5.7.2 | 5.7.1 | 1 | astra-w22 | high | L | ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.1.3 | Compare carry before owner replay given two eligible payments, launches and right arrival | 5.7.1 | 4 | astra-w22 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.1.4 | Transport the winning shot back to the other actual payment | 5.7.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5 | Specialize ShotTransfer to two retained outputs at the same message | 5.7.1 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5.1 | receiptOf gives l.At for the source trial at its issuedKey | 5.7.1.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5.2 | makeShot produces the source FirstTrial at the accepted digest and place | 5.7.1.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5.3 | makeShot produces the target FirstTrial at the source digest and place | 5.7.1.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnShot.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.1.5.4 | Produce a target Reading and Shot for each source Reading with Shot | 5.7.1.5 | 1 | astra-w22 | high | L | ReaderPhysicalFitted2752.md (bramcohen/astra-w19-supplier 70c7e38f6), NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderPhysicalPreview2752.md (bramcohen/astra-w19-supplier 30f47367e) |
| 5.7.1.5.4.1 | Choose the eligible successful cache witness using its own present cells | 5.7.1.5.4 | 3 | astra-w22 | med | S | ReaderPhysicalFitted2752.md (bramcohen/astra-w19-supplier 70c7e38f6), NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderPhysicalPreview2752.md (bramcohen/astra-w19-supplier 30f47367e) |
| 5.7.1.5.4.2 | Use eligibleCut across possibly distinct messages, digests and keys | 5.7.1.5.4 | 3 | astra-w22 | med | S | ReaderPhysicalFitted2752.md (bramcohen/astra-w19-supplier 70c7e38f6), NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderPhysicalPreview2752.md (bramcohen/astra-w19-supplier 30f47367e) |
| 5.7.1.5.4.3 | Compare mixed transitions preserving live slots and common demanded ranks | 5.7.1.5.4 | 3 | astra-w19 | high | M | ReaderPhysicalTraversal2752.md (bramcohen/astra-w19-supplier f9d9c8655) |
| 5.7.1.5.4.4 | Rule out a retry at the left owner endpoint, then use the right typed endpoint | 5.7.1.5.4 | 3 | astra-w19 | med | S | ReaderPhysicalFitted2752.md (bramcohen/astra-w19-supplier 70c7e38f6), NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderPhysicalPreview2752.md (bramcohen/astra-w19-supplier 30f47367e) |
| 5.7.1.5.4.5 | Transfer OrderAt directly from support and a synchronized suffix with a common member, without assuming an issued receipt | 5.7.1.5.4 | 3 | astra-w21 | med | S | ReaderLookupSupport2752.md (bramcohen/astra-w21-measure 71491ed04), ReaderPhysicalFitted2752.md (bramcohen/astra-w19-supplier 70c7e38f6) |
| 5.7.2 | Establish the upper gate across distinct eligible payments, owner follow-up tracked at 5.7.2.5 | 5.7 | 3 | astra-w22 | med | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.2.1 | Compare raw coefficients from both compatible sources | 5.7.2 | 4 | astra-w22 | med | S | Uniform2752NonceTopCoeff.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.2 | Compare prescribed chain packets for two different keys | 5.7.2 | 4 | astra-w22 | med | S | Uniform2752NonceTopTrace.lean, ReaderPhysicalLocal2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.2.1 | Preserve chainPacket through Cache.install and menu projections | 5.7.2.2 | 4 | astra-w22 | med | S | Uniform2752NonceTopTrace.lean, ReaderPhysicalLocal2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.2.2 | Use Attached, Keeps and undoPlaced separately on both sides | 5.7.2.2 | 4 | astra-w22 | med | S | Uniform2752NonceTopTrace.lean, ReaderPhysicalLocal2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.2.3 | Classify each scheduled step in the bank and upper family to apply upperRead | 5.7.2.2 | 4 | astra-w22 | med | S | Uniform2752NonceTopTrace.lean, ReaderPhysicalLocal2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3 | Compare Builder source words given equal bounded trees, seed equations and Scheduled on each side | 5.7.2 | 4 | astra-w22 | med | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.1 | Prove equal tree register for the matched pair of builder calls | 5.7.2.3 | 4 | astra-w22 | med | S | NonceBuilderInputs2752.md (bramcohen/astra-w22-nonce 920afefd8), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.1.1 | Identify seedWords with the first key at builder entry | 5.7.2.3.1 | 4 | astra-w22 | med | S | NonceBuilderInputs2752.md (bramcohen/astra-w22-nonce 920afefd8), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.1.2 | Identify seedWords with the second key at builder entry | 5.7.2.3.1 | 4 | astra-w22 | med | S | NonceBuilderInputs2752.md (bramcohen/astra-w22-nonce 920afefd8), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.1.3 | Show the matched tree lies in treesL at each reached lower layer | 5.7.2.3.1 | 4 | astra-w22 | med | S | NonceBuilderInputs2752.md (bramcohen/astra-w22-nonce 920afefd8), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.2 | Extract both Leaf.Built witnesses from Builder.cut at that tree | 5.7.2.3 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.3 | Compute the common group f/12, in-group index f%12 and offset 8k | 5.7.2.3 | 2 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.4 | Identify the group seed with the initial seedWords separately in each run | 5.7.2.3 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5 | Unbundle Builder.result to extract ResultLeaf traces without assuming Shared | 5.7.2.3 | 4 | astra-w22 | med | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.1 | selectBatch splits a trace at the requested leaf index | 5.7.2.3.5 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.2 | Apply Batch.frame separately to preserve the selected triple | 5.7.2.3.5 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.3 | Recur past an earlier index in each selection independently | 5.7.2.3.5 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4 | Compare the two selected ResultLeaf outputs using different seeds and hashes | 5.7.2.3.5 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.1 | Relate the initial polynomial words by shared coefficients despite distinct seeds | 5.7.2.3.5.4 | 4 | astra-w22 | med | S | Uniform2752NonceTopCoeff.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.1.1 | Select the scheduled tree and leaf by queryList_bind | 5.7.2.3.5.4.1 | 4 | astra-w22 | med | S | Uniform2752NonceTopCoeff.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.1.2 | Refresh at group start, read m+1 scatter words, retain through offset i | 5.7.2.3.5.4.1 | 4 | astra-w22 | med | S | Uniform2752NonceTopCoeff.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.1.3 | Match both PRF lists by CoeffAt and use AtLeaf.values on the two physical memories | 5.7.2.3.5.4.1 | 4 | astra-w22 | med | S | Uniform2752NonceTopCoeff.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.2 | Compare leaf, offset and index at chain entry | 5.7.2.3.5.4 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.3 | Compare each Via trace to one common reference endpoint list with arbitrary flags | 5.7.2.3.5.4 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.3.1 | Bound the Horner point by 264 and polynomial length by 25 | 5.7.2.3.5.4.3 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.3.2 | Generalize PlainAt.query to the actual difference flag and match the eight words | 5.7.2.3.5.4.3 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.3.3 | Generalize foldQuery and match the reversed schedule and high mask | 5.7.2.3.5.4.3 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.3.3.1 | For ht0 and ht2 take 12 plain chains and unpadded pairs | 5.7.2.3.5.4.3.3 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.3.3.2 | For ht1 take 13 plain chains and pad the right operand only at pair 6 | 5.7.2.3.5.4.3.3 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.3.4 | Use Scheduled and turn_spec to transport the live node through one turn | 5.7.2.3.5.4.3 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.3.5 | Frame earlier endpoint limbs through Endpoint and Saved, then frame polynomial and tree through Chain | 5.7.2.3.5.4.3 | 4 | astra-w22 | med | S | SignLogRetainedChain2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.5.4.4 | Read the equal endpoint via source_off and the two output dispatches | 5.7.2.3.5.4 | 4 | astra-w22 | med | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.3.6 | Transport both stored triples back to the logical source address | 5.7.2.3 | 5 | astra-w22 | low | S | SignLogRetainedBatch2752.lean (bramcohen/astra-w22-nonce 16bdc0301), NonceBuilder2752.md (bramcohen/astra-w22-nonce 76e3ec6df) |
| 5.7.2.4 | From equal top targets compare lower results and construct the second cut | 5.7.2 | 4 | astra-w22 | med | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.1 | Use phaseAllowed to recover one-block headers of kinds 1, 9 and 2 | 5.7.2.4 | 4 | astra-w22 | low | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.2 | Exclude cls and every leaf row on each actual heap phase | 5.7.2.4 | 4 | astra-w22 | low | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.3 | Preserve callback permission through setup and retries and identify byte 4 | 5.7.2.4 | 4 | astra-w22 | low | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.4 | Strengthen together with PublicAt for the entire search suffix | 5.7.2.4 | 4 | astra-w22 | med | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.5 | Reindex the physical and model Shared witnesses only on valid triples | 5.7.2.4 | 4 | astra-w22 | med | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.6 | Construct CallSide from place, input and actual top target | 5.7.2.4 | 4 | astra-w22 | med | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.7 | Exclude the empty tag using left base_zero | 5.7.2.4 | 4 | astra-w22 | med | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.8 | Replay the two right model suffixes after their own setup retaining Won | 5.7.2.4 | 4 | astra-w22 | med | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.9 | Obtain the two base and two chosen Selected witnesses on the appropriate lists | 5.7.2.4 | 4 | astra-w22 | med | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.4.10 | Apply selectedAcross, extend mid and low, then close RingCut at ht0 | 5.7.2.4 | 4 | astra-w22 | med | S | NonceUpperAcross2752.md (bramcohen/astra-w22-nonce 0e643e357), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e) |
| 5.7.2.5 | Compare common owner control demands at distinct digests for 2.1 only, outside same-digest ShotTransfer | 5.7.2 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.2.5.1 | Both normalized FirstTrial witnesses in ShotTransfer use the source digest and place | 5.7.2.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSupplier.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.2.5.2 | Pair the common owner demands when distinct accepted digests reach the same place | 5.7.2.5 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.2.6 | Discharge the initial HT3 target and remove the target equality premise | 5.7.2 | 4 | astra-w22 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.1 | Identify the entire leaf array by leavesEval and Scheduled on firstTree | 5.7.2.6 | 4 | astra-w22 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.2 | Derive PublicAt along every scan and recovery query | 5.7.2.6 | 4 | astra-w22 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.3 | Apply evalList before projecting the fullPass result | 5.7.2.6 | 4 | astra-w22 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.4 | Strengthen first pass with atPick using Wf, Rep and Indexed | 5.7.2.6 | 4 | astra-w21 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.5 | Strengthen recovery with atPickH at fuel 9 using Store and Links | 5.7.2.6 | 4 | astra-w21 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.6 | Keep atPair through Offer.finish and walk | 5.7.2.6 | 4 | astra-w21 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.7 | Identify the first return length via dualTrace and Prefix.finish | 5.7.2.6 | 4 | astra-w21 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.8 | Compose saved words through the common per-payment boot state | 5.7.2.6 | 4 | astra-w21 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.9 | Descend at i/2 on the original tree states, then copy the two words and leaf half | 5.7.2.6 | 4 | astra-w21 | med | S | NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.2.6.10 | Apply answer_root, fullPassAcross and targetAcross to the same tree pair | 5.7.2.6 | 4 | astra-w22 | low | S | NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd), AuditReaderUpper2752.md (bramcohen/astra-w19-supplier 9bde3e701) |
| 5.7.3 | Transport offer tag 4 replies across the cut | 5.7 | 1 | astra-w22 | med | M | Uniform2752NonceDirectGate.lean, NonceCount2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.1 | DirectGate.read handles recorded tag 4 and fixed nonchain tag 0 | 5.7.3 | 5 | astra-w22 | low | S | Uniform2752NonceDirectGate.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.1.1 | Physical.word_zero and shape_disj exclude the low-byte gate | 5.7.3.1 | 5 | astra-w22 | low | S | Uniform2752NonceDirectGate.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.1.2 | Packets.offer_class classifies the offer | 5.7.3.1 | 5 | astra-w22 | low | S | Uniform2752NonceDirectGate.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.3.2 | Extend recorded and fixed in directInput and prove Fits | 5.7.3 | 3 | astra-w22 | med | M | NonceDirect2752.md (bramcohen/astra-w22-nonce fcd69ebc2) |
| 5.7.3.3 | Compare the original and normalized firstHash on tag 4 | 5.7.3 | 3 | astra-w22 | low | S | Uniform2752NonceDirectGate.lean (bramcohen/astra-w22-nonce 16bdc0301), ReaderPhysicalEligible2752.md (bramcohen/astra-w19-supplier 3756a6acb) |
| 5.7.3.4 | Compare the two offer traces at 2.5 | 5.7.3 | 1 | astra-w21 | med | M | ReaderStepCensus2752.md (bramcohen/astra-w21-measure 54313f539), ReaderPhysicalSupport2752.md (bramcohen/astra-w19-supplier 83b7932f8) |
| 5.7.4 | Prove byte equality for a common ticket in two trials | 5.7 | 1 | astra-w22 | high | L | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnBytes.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.1 | Receipt.At.shared identifies salt, word, roots, accepted digest, place, profile and across | 5.7.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.2 | Receipt.Shared.sameBytes reduces equality to Fields and readout | 5.7.4 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.2.1 | Identify the left payload as some z from its receipt | 5.7.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.2.2 | Identify the right payload as some y from its receipt | 5.7.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.2.3 | Receipt.Shared.reads combines both sets of recorded fields | 5.7.4.2 | 5 | astra-w22 | low | S | Uniform2752NonceReturnFields.lean, Uniform2752NonceReturnReceipt.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.3 | Compare saved slots in the two heaps | 5.7.4 | 4 | astra-w22 | med | S | ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e), NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.3.1 | Front.callbackTrail gives the two actual head trails | 5.7.4.3 | 5 | astra-w22 | low | S | ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e), NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.3.2 | Establish callbackPairAt for each common completion using selectedWords | 5.7.4.3 | 4 | astra-w22 | med | S | NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.3.2.1 | Strengthen Together at its final turn with TwinAnswer and preserve both Completed witnesses under suffix replay | 5.7.4.3.2 | 4 | astra-w22 | med | S | NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.3.2.2 | Retain ScanKept at skipped and failed cells through history and reentry | 5.7.4.3.2 | 4 | astra-w22 | med | S | NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.3.2.3 | Use leaf_eq and TopRun.marks on the same full leaf array | 5.7.4.3.2 | 4 | astra-w22 | med | S | NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.3.2.4 | Keep MarkRead for the common forward node at each round on the selected zero-difference leaf | 5.7.4.3.2 | 4 | astra-w22 | med | S | NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.3.2.5 | Use head.carry to compare the incoming triples at both lower reveals | 5.7.4.3.2 | 4 | astra-w22 | low | S | NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.3.2.6 | Apply fixedMark at each of the three intervals | 5.7.4.3.2 | 4 | astra-w22 | low | S | NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.3.3 | Replace common LowRun entry by separate logged descents to the same U array | 5.7.4.3 | 4 | astra-w22 | med | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.4.3.3.1 | Add PaintedAt to Series.zero and Series.succ by retaining the actual hit registers | 5.7.4.3.3 | 4 | astra-w22 | med | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.4.3.3.2 | Move the same extra field through ColumnWay.result and PrefixCells.step | 5.7.4.3.3 | 4 | astra-w22 | med | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.4.3.3.3 | At row 45 use the actual port, seedLabel and guardLabel with radix 135 | 5.7.4.3.3 | 4 | astra-w22 | med | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.4.3.3.4 | At lower rows use both child bounds, pairReply and the radix 131 unary steps | 5.7.4.3.3 | 4 | astra-w22 | med | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.4.3.4 | Compare the saved guard and siblings directly using their painted degrees | 5.7.4.3 | 4 | astra-w22 | med | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.4.3.4.1 | Keep the guard and all painted cells of higher rows through each descent step | 5.7.4.3.4 | 4 | astra-w22 | low | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.4.3.4.2 | Use the equal accepted digits and U equations at their actual degrees | 5.7.4.3.4 | 4 | astra-w22 | low | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.4.3.4.3 | Move all three lanes through the copy and Held.left to each physical callback | 5.7.4.3.4 | 4 | astra-w22 | low | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.4.3.5 | saved_pair yields the selected triple equalities under these hypotheses | 5.7.4.3 | 5 | astra-w22 | low | S | ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e), NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), NonceUpperMarks2752.md (bramcohen/astra-w22-nonce 7b31a5b38), AuditReaderMarks2752.md (bramcohen/astra-w19-supplier 02f0b91a0) |
| 5.7.4.4 | Compare left outputs | 5.7.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.4.1 | Match the opposite half link from x17 at the two tips | 5.7.4.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.4.2 | Compare the half record's last writes at 24, 32 and 40 | 5.7.4.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.5 | Compare right outputs | 5.7.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.5.1 | Match the chosen half and then the opposite quarter link | 5.7.4.5 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.5.2 | Compare the opposite quarter record's last writes at 24, 32 and 40 | 5.7.4.5 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.6 | Compare every bank word | 5.7.4 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.6.1 | Match the callback query operands and apply the tag 4 rule to both answers | 5.7.4.6 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.6.2 | Compute the common winningMark displacement from the decoded answer at j | 5.7.4.6 | 3 | astra-w22 | low | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.6.3 | Compare each selected triple at displacements 0, 8 and 16 | 5.7.4.6 | 1 | astra-w22 | med | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.7 | Compare every nonce word | 5.7.4 | 4 | astra-w22 | med | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.7.1 | Pair depth-zero chosen nonce sources at ht0, ht1 and ht2 | 5.7.4.7 | 4 | astra-w22 | med | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.7.1.1 | Exclude all result PCs in the path windows and in revealWindows, checking the final exclusive endpoint | 5.7.4.7.1 | 4 | astra-w22 | low | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.7.1.2 | Forbid a return at every positive fuel by dispatch and before_reveal induction | 5.7.4.7.1 | 4 | astra-w22 | med | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.7.1.3 | Compare prefixes at the later length and identify the two successful callback states from one search entry | 5.7.4.7.1 | 4 | astra-w22 | low | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.7.1.4 | Run Together at the right physical seek and replay the suffix prefix on its hash | 5.7.4.7.1 | 4 | astra-w22 | med | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.7.1.5 | Use Safe at the cursor, Won.shared and Picked.inputs on each actual and reconstructed callback | 5.7.4.7.1 | 4 | astra-w22 | med | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.7.1.6 | Identify given picked pairs with pairsOf through depth by descending induction | 5.7.4.7.1 | 4 | astra-w22 | med | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.7.1.7 | Transfer both slots at offsets zero, eight and sixteen via two views and the common heap | 5.7.4.7.1 | 4 | astra-w22 | low | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.7.1.8 | Construct a traced receipt with all three physical searches | 5.7.4.7.1 | 4 | astra-w22 | med | M | NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c) |
| 5.7.4.7.1.8.1 | Expose the very stage of handedStep with first equal to the search result in Search.pass | 5.7.4.7.1.8 | 4 | astra-w22 | med | S | NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c) |
| 5.7.4.7.1.8.2 | Use ht2, ht1 and ht0 entries at the concrete preceding step endpoints | 5.7.4.7.1.8 | 4 | astra-w22 | med | S | NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c) |
| 5.7.4.7.1.8.3 | Fix initial Held states as parameters through the owner induction and its retry continuations | 5.7.4.7.1.8 | 4 | astra-w22 | med | S | NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c) |
| 5.7.4.7.1.8.4 | Recover the ordinary selection and the fixed pair at the selected success | 5.7.4.7.1.8 | 4 | astra-w22 | low | S | NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c) |
| 5.7.4.7.1.8.5 | Match ring states by comparing both 359-step prefixes | 5.7.4.7.1.8 | 4 | astra-w22 | low | S | NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c) |
| 5.7.4.7.1.8.6 | Build prior with the three exact stages and keep each first state through all moves | 5.7.4.7.1.8 | 4 | astra-w22 | med | S | NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c) |
| 5.7.4.7.1.8.7 | Return this bundle through paidSplit, the bank induction and receiptOf, specializing bytesOfHeads | 5.7.4.7.1.8 | 4 | astra-w22 | med | S | NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c) |
| 5.7.4.7.2 | Match the two HT3 nonce values at the common top index | 5.7.4.7 | 4 | astra-w22 | med | S | ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd) |
| 5.7.4.8 | Compare ring readouts | 5.7.4 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.8.1 | Follow both selected links in each actual tip | 5.7.4.8 | 1 | astra-w22 | high | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.8.2 | Identify the writer of the 32-bit word at selected quarter + 48 | 5.7.4.8 | 1 | astra-w22 | high | M | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.9 | Compare every leaf word | 5.7.4 | 4 | astra-w22 | med | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.9.1 | Compare the three opposite lower labels and the top label | 5.7.4.9 | 4 | astra-w22 | med | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.9.2 | Apply the same newCT divisor at each wire index | 5.7.4.9 | 3 | astra-w22 | low | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.10 | Compare selected sibling values, or compare encoded path coordinates under packedAt | 5.7.4 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.10.1 | packedAt substitutes equality of encoded path vectors for equality of raw opponents | 5.7.4.10 | 3 | astra-w22 | low | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.10.2 | Each actual source_at gives the corresponding opponent value via Retained.source | 5.7.4.10 | 5 | astra-w22 | low | S | SignLogActualSiblings2752.lean, SignLogRetained2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.10.3 | cursors computes the common segment boundaries for all four profiles | 5.7.4.10 | 5 | astra-w22 | low | S | ReaderFieldsRender2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.4.10.4 | Match the top segment's physical sources across the two runs | 5.7.4.10 | 4 | astra-w22 | med | S | ReaderUpperAcross2752.md (bramcohen/astra-w21-measure 6abafc73e), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621), NonceFullPass2752.md (bramcohen/astra-w22-nonce b037832bd) |
| 5.7.4.10.5 | Match the lower segments' physical sources across the two runs | 5.7.4.10 | 4 | astra-w22 | med | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.10.5.1 | Use count−(q+1)+1 at positive depth and compare the raw pair with the same route bit | 5.7.4.10.5 | 4 | astra-w22 | low | S | NonceLowerCallback2752.md (bramcohen/astra-w22-nonce 470697a8f), AuditReaderLower2752.md (bramcohen/astra-w19-supplier 85c350236), NonceLowerReceipt2752.md (bramcohen/astra-w22-nonce ac346cb6c), AuditReaderReceipt2752.md (bramcohen/astra-w19-supplier 0c01adb6c), NonceTopAudit2752.md (bramcohen/astra-w22-nonce 745f07621) |
| 5.7.4.10.6 | Match the owner segment's physical sources across the two runs | 5.7.4.10 | 1 | astra-w22 | high | L | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.11 | Reduce distinct messages on one issued ticket to shared post-startup observations | 5.7.4 | 3 | astra-w22 | med | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.11.1 | Shared.word and Shared.place identify Paid.rowIndex by substitution | 5.7.4.11 | 3 | astra-w22 | low | S | NonceReadout2752.md (bramcohen/astra-w22-nonce 4e4f23e0f) |
| 5.7.4.11.2 | Remove shared startup by evaluating the two seed ports separately at each row-45 site | 5.7.4.11 | 4 | astra-w22 | med | S | NonceLowMarks2752.md (bramcohen/astra-w22-nonce faa71a361), ReaderLowAudit2752.md (bramcohen/astra-w21-measure aafacfc8e) |
| 5.7.5 | saltsOfExclusion deduces equal salt for a fixed message given cross-trial exclusion | 5.7 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSalts.lean, Uniform2752NonceReturnPicks.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.5.1 | Order the two selected payments on the common schedule | 5.7.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSalts.lean, Uniform2752NonceReturnPicks.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.7.5.2 | Apply the cross-trial exclusion of 5.6 to the strict case | 5.7.5 | 5 | astra-w22 | low | S | Uniform2752NonceReturnSalts.lean, Uniform2752NonceReturnTransfer.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8 | Instantiate R9 release, StepsOff and signal on the actual verifier | 5 | 1 | astra-w22 | high | L | ReaderVerifierRelease2752.lean, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1 | won_priced recovers the winning verifier trace under the price hypotheses | 5.8 | 5 | astra-w22 | low | S | ReaderWinningWalk2752.lean, ReaderWinningMachine2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.1 | ReaderWinningLog, Machine, Walk and Pad expose the winning execution | 5.8.1 | 5 | astra-w22 | low | S | ReaderWinningLog2752.lean, ReaderWinningPad2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2 | Specialize execution to the switched program inputs and final memory | 5.8.1 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.1 | Prove same for the switched verifier | 5.8.1.2 | 1 | astra-w22 | med | S | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.2 | Supply kg at the installed public key | 5.8.1.2 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.3 | Deduce floor ≥ 3 from 380724 calls | 5.8.1.2 | 2 | astra-w22 | low | S | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.4 | Supply low for every signing call | 5.8.1.2 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.5 | Extract win at budget Q from Keep | 5.8.1.2 | 5 | astra-w22 | low | S | ReaderWriterLaunch2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.6 | Supply PaidIssues for the compiled capped tree and padding 3115008 | 5.8.1.2 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.7 | Prove room from 380724 + (Q−6) ≥ 4 + Q | 5.8.1.2 | 2 | astra-w22 | low | S | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.2.8 | Specialize agree at time N and identify the padded history | 5.8.1.2 | 1 | astra-w22 | med | S | ReaderWinningWalk2752.lean, ReaderWriterFloor2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.3 | Use the corrected physical cursor from logical field 180 down to 144 | 5.8.1 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.1.3.1 | Compute 0x70000 + 144 × 24 = 0x70d80 | 5.8.1.3 | 2 | astra-w22 | low | S | ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2 | machine_of_replay obtains Machine under the verifier equality and log hypotheses | 5.8 | 5 | astra-w22 | low | S | ReaderPassingMachine2752.lean, ReaderPassingQueries2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.1 | ReaderPassingMachine, Queries and Start recover initial queries | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingStart2752.lean, ReaderPassingQueries2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.2 | PassingPairs and Plain recover pair and plain reads | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingPairs2752.lean, ReaderPassingPlain2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.3 | PassingLower, Load and Owner recover lower operands | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingLower2752.lean, ReaderPassingOwner2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.4 | PassingUnary and Layer recover unary chains | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingUnary2752.lean, ReaderPassingLayer2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.5 | PassingRing, Sibling and Path expose the final path | 5.8.2 | 5 | astra-w22 | low | S | ReaderPassingRing2752.lean, ReaderPassingSibling2752.lean, ReaderPassingPath2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6 | Identify these queries with the physical tape and verifier observation order | 5.8.2 | 1 | astra-w22 | med | M | ReaderWinningWalk2752.lean, ReaderPassingMachine2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.1 | Extract ok and novel from the actual winning finish | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderWinningMachine2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.2 | Obtain issues from the issue log invariant | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderWinningLog2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.3 | Obtain answers from the sign log invariant | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderWinningLog2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.4 | Recover message and calls via passing_list | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderPassingMachine2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.2.6.5 | Transfer the verifier reads through padding | 5.8.2.6 | 5 | astra-w22 | low | S | ReaderWinningPad2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3 | Connect retained issues to valid release history | 5.8 | 1 | astra-w22 | high | L | ReaderInstalledHistory2752.lean, ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.1 | CreationTable.joined and selected link retained columns and cuts | 5.8.3 | 5 | astra-w22 | low | S | SignLogRetainedJoin2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.2 | Front.selectedOfRecords obtains the chosen records | 5.8.3 | 5 | astra-w22 | low | S | SignLogRetainedJoin2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.3 | ReaderReleaseTrace.valid preserves validity of historyCore | 5.8.3 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.4 | ReaderReleaseTrace.later gives growth under one history update | 5.8.3 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.5 | Bind signed to the actual paid ticket and returned bytes | 5.8.3 | 1 | astra-w22 | high | L | ReaderActiveWriter2752.lean, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.5.1 | ReaderReleaseTrace.signed extracts the issue and its chosen salt | 5.8.3.5 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.5.2 | Identify chosen with the actual retained choice at the issue | 5.8.3.5 | 1 | astra-w22 | high | L | R9aWriter2752.md, ReaderActiveWriter2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.5.3 | Compare two outputs at a shared salt and message using physical operand equality | 5.8.3.5 | 1 | astra-w22 | high | L | ReaderVerifierRelease2752.lean, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.6 | ReaderReleaseTrace.seen gives an observed or signed frame given read and present | 5.8.3 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.3.7 | no_issue excludes a matching issued frame given SameOpening and Ends | 5.8.3 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4 | Descend backwards from the top output to an unsigned core or a charged event | 5.8 | 4 | astra-w22 | med | M | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.1 | Rule out a free unmarked top output absent the corresponding hit | 5.8.4 | 4 | astra-w22 | low | S | ReaderUpperRecovery2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.2 | Follow prescribed-to-prescribed transitions through repeat or merge | 5.8.4 | 4 | astra-w22 | low | S | ReaderUpperRecovery2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.3 | Account for the mixed free-to-prescribed transition | 5.8.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.4 | Split all-free paths into ordered first reads and the inversions in 5.9 | 5.8.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.5 | Descend the 46 lower rows through pair and unary first reads | 5.8.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.6 | Exclude Id and Mem contradictions at actual first reads | 5.8.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderR9Proof2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.4.7 | Invoke InC.mate, leaf and join grant closure on the actual history | 5.8.4 | 3 | astra-w22 | med | M | ReaderGrantClosure2752.lean, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5 | release_pair supplies so from off and supply | 5.8 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.1 | ReaderReleaseRows.PacketRows.steps yields the descent steps from rows | 5.8.5 | 5 | astra-w22 | low | S | ReaderReleaseRows2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.2 | Instantiate P, xsA and yA from the heard core | 5.8.5 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3 | Prove all packet-row premises off I, L and η | 5.8.5 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.1 | Define A, B and Id from the issued and passing operands | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.2 | Prove lastB by identifying B 45 with 13 plus the terminal cut | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.3 | Prove start at both row-zero sites and degree zero | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.4 | Supply unary for the sibling below cutDeg | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.5 | Supply unary for the active site below B j | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.6 | Supply pair for j below 45 and both successor bits | 5.8.5.3 | 4 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.5.3.7 | Prove actual by realizing each needed read in the winning trace | 5.8.5.3 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6 | release_pair supplies signal under the same off and supply | 5.8 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1 | localRun turns the scan event into the alarm given Machine and Installed | 5.8.6 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.1 | ReaderReleaseTrace.signal reduces the assertion to read, present, covered and noIssue | 5.8.6.1 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.2 | Prove read for the actual framed message query in es | 5.8.6.1 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.3 | Prove present for the same salt and message in T | 5.8.6.1 | 3 | astra-w22 | med | M | ReaderUpperRecovery2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.4 | Derive covered from the gathered event on the actual branch | 5.8.6.1 | 1 | astra-w22 | high | L | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.1.5 | Derive noIssue from 5.8.3.7 for every prior issue | 5.8.6.1 | 5 | astra-w22 | low | S | ReaderReleaseTrace2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.2 | On I or L choose xsA empty, making the event premise impossible | 5.8.6 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.2.1 | Uniform2752PlayerPathKeepG.event_nil excludes the scan event for any point and answer | 5.8.6.2 | 6 | astra-w22 | low | S | Uniform2752PlayerPathKeepG.lean (main 9b5586cc3) |
| 5.8.6.2.2 | Unfold StepsOff to use the actual list only off I and L | 5.8.6.2 | 5 | astra-w22 | low | S | ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3 | Instantiate Installed on this one winning history off I, L and η | 5.8.6 | 1 | astra-w22 | high | L | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3.1 | list_eq uses the reverse ordered first-issue answers | 5.8.6.3 | 3 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3.2 | answer_eq chooses the actual final message digest | 5.8.6.3 | 3 | astra-w22 | low | S | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3.3 | Match alarm to the physical Stopped.signal event | 5.8.6.3 | 1 | astra-w22 | high | M | ReaderLaunchWitness2752.md, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.8.6.3.4 | Supply writer from the physical issued path and recovered operands | 5.8.6.3 | 1 | astra-w22 | high | L | ReaderActiveWriter2752.lean, ReaderVerifierRelease2752.lean (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9 | Supply hL_pop on the pre-exchange tape population | 5 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.1 | hL_pop_of_preExchange combines hcov, hnt and hpair | 5.9 | 6 | astra-w22 | low | S | ReaderPopSuppliers2752.lean (main 9b5586cc3) |
| 5.9.1.1 | Build equiv from E₀ × Tp N to Ω₀ and redo exchange for each suffix | 5.9.1 | 4 | astra-w22 | low | S | ReaderR9Proof2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.1.2 | Check hN by comparing the physical horizon with 2^127 | 5.9.1 | 2 | astra-w22 | low | S | ReaderWriterLaunch2752.lean, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.1.3 | Show hUs projects to UsE | 5.9.1 | 4 | astra-w22 | low | S | ReaderR9Proof2752.md, ReaderR9Recheck2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.1.4 | Define L false off Us for hL_off | 5.9.1 | 3 | astra-w22 | low | S | ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.2 | hcov covers the nonterminal match or a time inversion | 5.9 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.2.1 | Identify the free first-read indices a,b,c | 5.9.2 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.2.2 | Split unequal times into the four inversion cases or ordered reads | 5.9.2 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.3 | hnt prices a nonterminal match by floorQ² | 5.9 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.3.1 | Prove the test predictable before word i | 5.9.3 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.3.2 | Count the possible word completions fixing the intermediate | 5.9.3 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4 | hpair costs floorQ² (h2_2752 + 3 h3_2752) | 5.9 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.1 | Double b<a pays terminal at b and link at a | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.2 | Triple c<b pays terminal at c and link at b | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.3 | Triple b<a<c pays link at a then the successor of b after a | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.4 | Triple b<c<a pays the successor of b before a then link at a | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.5 | Show the predictable first-successor indicators sum to at most one | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.9.4.6 | Recover the full earlier intermediate from the fixed packet for the link count | 5.9.4 | 4 | astra-w22 | low | S | ReaderR9Recheck2752.md, ReaderLaunchWitness2752.md (bramcohen/astra-w22-nonce 16bdc0301) |
| 5.10 | Account for section 5 in the 32 MiB source closure | 5 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.1 | Enumerate reachable nonce and reader modules from the switched root | 5.10 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.1.1 | Count 211 nonce files and 418 reader, retained or R9a files by disjoint name filters | 5.10.1 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.1.2 | Intersect the final queue manifests with the section entry closures at identical revisions | 5.10.1 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.2 | Count their incremental source bytes after deduplication with other sections | 5.10 | 1 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.2.1 | Compute 770413 + 1752102 = 2522515 source bytes before reachability filtering | 5.10.2 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.2.2 | Assign each shared path to its least section index to make the contributions disjoint | 5.10.2 | 3 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.3 | Reconcile byte totals with the global closure | 5.10 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.10.3.1 | Check revised archive bytes and actual entry count after consolidation | 5.10.3 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11 | Account for section 5 in the 10 h verification gate | 5 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.1 | Obtain queue measurements for all reachable section modules | 5.11 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.1.1 | Count zero matching module names in the historical timing CSV | 5.11.1 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.1.2 | Match clean queue timings to source and dependency revisions | 5.11.1 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.2 | Reconcile the measured contribution with the root verification schedule | 5.11 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.2.1 | Compute 57 < 36000/629 < 58 seconds per file for the hypothetical serial inventory | 5.11.2 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.11.2.2 | Measure scheduled root elapsed time including initialization and final checks | 5.11.2 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12 | Check the 24 GiB per-module limit | 5 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.1 | Collect peak memory for each reachable section module via the queue | 5.12 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.1.1 | Match queue peaks to all reachable entries after any splits | 5.12.1 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.2 | Verify the maximum and remeasure any split modules | 5.12 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.2.1 | Convert 24 GiB to 24576 MiB | 5.12.2 | 2 | astra-w22 | low | S | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |
| 5.12.2.2 | Check no swap and concurrent whole-run memory in the final schedule | 5.12.2 | 1 | astra-w22 | med | M | NonceResources2752.md (bramcohen/astra-w22-nonce e14a93b4d) |

## 6. Retained, interior and late bills

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 6 | Supply retain, joint and late to images2752_low_bill_of_bands | 1.2 | 5 | astra-w17 | med | M | [LowBalance2752](../../src/LowBalance2752.lean) |
| 6.1 | retain via retain_of_numerators at F=1136 gives ∑ retainedAt ≤ 1136.123 | 6 | 5 | astra-w17 | med | M | bramcohen/astra-w23-source 275c88ebb SourceTargets2752 |
| 6.1.1 | retainOfCommon consumes CommonPairRows and dutyPrice at the installed grid | 6.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceTargets2752 |
| 6.1.1.1 | Uniform2752RetainAssembly.retainOfCommon | 6.1.1 | 6 | astra-w17 | low | S | [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.1.2 | CommonPairRows follows by applying direct_budget to 6.1.2 | 6.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceTargets2752 |
| 6.1.1.2.1 | directLimit divides pairTicks·2^512 down by 10^6 so direct_budget by Nat.div_mul_le_self | 6.1.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceTargets2752 |
| 6.1.1.3 | source_walk gives dutyPrice ≤ 117578906/10^6 | 6.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceWalkGrid2752 |
| 6.1.1.3.1 | WidthRows via FixedUnit.receipts on bound 6.1.3 and pay first_budget | 6.1.1.3 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceWalkReceipt2752 |
| 6.1.1.3.1.1 | first_budget by floor division of widthTicks times the population denominator | 6.1.1.3.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceTargets2752 |
| 6.1.1.3.1.2 | FixedUnit.total_eq identifies the rational cost after cancelling the positive population unit | 6.1.1.3.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceWalkExact2752 |
| 6.1.1.3.1.2.1 | positive_unit for every installed width and load by positivity of its factors | 6.1.1.3.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceWalkReceipt2752 |
| 6.1.1.3.2 | source_joined sums the three widths at sourceCuts for q≥6 | 6.1.1.3 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceWalkGrid2752 |
| 6.1.1.3.2.1 | joined_eq_sum at settingsAt up to load 19 | 6.1.1.3.2 | 6 | astra-w17 | low | S | [Uniform2754LightJoinedSplit](../../src/Uniform2754LightJoinedSplit.lean) |
| 6.1.1.3.2.2 | Sources.joined_large and flightUpper give eight subtotals for larger loads via entire | 6.1.1.3.2 | 6 | astra-w17 | low | S | [Uniform2754LightLargeTickets](../../src/Uniform2754LightLargeTickets.lean) |
| 6.1.1.3.2.2.1 | Capped.validated supplies Correct grid | 6.1.1.3.2.2 | 6 | astra-w17 | low | S | [Uniform2754ChainWarmProofTraceReady](../../src/Uniform2754ChainWarmProofTraceReady.lean) |
| 6.1.1.3.2.2.2 | flightUpper uses the Check and ready proofs of 6.1.1.3.2.3–4 | 6.1.1.3.2.2 | 6 | astra-w17 | low | S | [Uniform2754ChainRadiusProofJointShiftLightTop](../../src/Uniform2754ChainRadiusProofJointShiftLightTop.lean) |
| 6.1.1.3.2.2.3 | entire bounds the measured cost by the eight subtotals | 6.1.1.3.2.2 | 6 | astra-w17 | low | S | [Uniform2754ChainRadiusProofJointShiftLightTotal](../../src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean) |
| 6.1.1.3.2.3 | Reuse.check_grid verifies the cuts | 6.1.1.3.2 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardGrid](../../src/Uniform2752WalkGuardGrid.lean) |
| 6.1.1.3.2.3.1 | check_of_links applies tests_all for every requested stage | 6.1.1.3.2.3 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardCheck](../../src/Uniform2752WalkGuardCheck.lean) |
| 6.1.1.3.2.3.1.1 | la identifies grid.a with Cube16B1.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardCheck](../../src/Uniform2752WalkGuardCheck.lean) |
| 6.1.1.3.2.3.1.2 | lb identifies grid.b with Cube32B1.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardCheck](../../src/Uniform2752WalkGuardCheck.lean) |
| 6.1.1.3.2.3.1.3 | lc identifies grid.c with Cube64B1.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardCheck](../../src/Uniform2752WalkGuardCheck.lean) |
| 6.1.1.3.2.3.1.4 | lm identifies grid.m with Cube16B7.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardCheck](../../src/Uniform2752WalkGuardCheck.lean) |
| 6.1.1.3.2.3.1.5 | curve_cube and LeanBridge.stage dispatch early widths and shared late book | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardCheck](../../src/Uniform2752WalkGuardCheck.lean) |
| 6.1.1.3.2.3.1.6 | seed_bound for q≤28 and u in {16,32,64} | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardCheck](../../src/Uniform2752WalkGuardCheck.lean) |
| 6.1.1.3.2.4 | Reuse.ready_grid supplies grid readiness | 6.1.1.3.2 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardGrid](../../src/Uniform2752WalkGuardGrid.lean), [Uniform2752WalkGuardReady](../../src/Uniform2752WalkGuardReady.lean) |
| 6.1.1.3.2.4.1 | ready_of_links uses the same la, lb, lc, lm identities at 6.1.1.3.2.3.1 | 6.1.1.3.2.4 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardGrid](../../src/Uniform2752WalkGuardGrid.lean), [Uniform2752WalkGuardReady](../../src/Uniform2752WalkGuardReady.lean) |
| 6.1.1.3.2.4.2 | mass_lt_all bounds every saved mass from cubes and seed | 6.1.1.3.2.4 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardGrid](../../src/Uniform2752WalkGuardGrid.lean), [Uniform2752WalkGuardReady](../../src/Uniform2752WalkGuardReady.lean) |
| 6.1.1.3.2.4.3 | tests_all and reflexivity produce Stream.Saved | 6.1.1.3.2.4 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardGrid](../../src/Uniform2752WalkGuardGrid.lean), [Uniform2752WalkGuardReady](../../src/Uniform2752WalkGuardReady.lean) |
| 6.1.1.3.2.4.4 | column_lt controls each gross column of the eligible state | 6.1.1.3.2.4 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardGrid](../../src/Uniform2752WalkGuardGrid.lean), [Uniform2752WalkGuardReady](../../src/Uniform2752WalkGuardReady.lean) |
| 6.1.1.3.2.4.5 | fromSaved combines the column bounds and the saved stream | 6.1.1.3.2.4 | 6 | astra-w17 | low | S | [Uniform2752WalkGuardGrid](../../src/Uniform2752WalkGuardGrid.lean), [Uniform2752WalkGuardReady](../../src/Uniform2752WalkGuardReady.lean) |
| 6.1.1.3.2.5 | glue combines structural subtotal bound and three width bounds | 6.1.1.3.2 | 6 | astra-w17 | low | S | [RetainWidthSplit2752](../../src/RetainWidthSplit2752.lean) |
| 6.1.1.3.2.6 | joinedBound gives measured t ≤ joined t | 6.1.1.3.2 | 6 | astra-w17 | low | S | [Uniform2754ChainRadiusProofJointShiftLightJoined](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean) |
| 6.1.1.3.2.7 | RetainRefinedCaps2752.ticks sums widthTicks by reduction at q≥6 | 6.1.1.3.2 | 6 | astra-w17 | low | S | [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.1.3.3 | paidThree, paidFourOnce and FiveCandidate.paidFive cover q=3,4,5 | 6.1.1.3 | 6 | astra-w17 | low | S | [Uniform2754ChainRadiusProofJointShiftLightPriceThree](../../src/Uniform2754ChainRadiusProofJointShiftLightPriceThree.lean) |
| 6.1.1.3.3.1 | paidThree at q=3 gives measured 2 ≤ 350957700/10^9 | 6.1.1.3.3 | 6 | astra-w17 | low | S | [Uniform2754ChainRadiusProofJointShiftLightPriceThree](../../src/Uniform2754ChainRadiusProofJointShiftLightPriceThree.lean) |
| 6.1.1.3.3.2 | paidFourOnce at q=4 gives measured 3 ≤ 54626071/10^9 | 6.1.1.3.3 | 6 | astra-w17 | low | S | [Uniform2754ChainRadiusProofJointShiftLightFourOnce](../../src/Uniform2754ChainRadiusProofJointShiftLightFourOnce.lean) |
| 6.1.1.3.3.3 | FiveCandidate.paidFive at q=5 gives measured 4 ≤ 976935797/10^9 | 6.1.1.3.3 | 6 | astra-w17 | low | S | [Uniform2754ChainRadiusProofJointShiftLightFiveTotal](../../src/Uniform2754ChainRadiusProofJointShiftLightFiveTotal.lean) |
| 6.1.1.3.4 | q≤2 has zero forward rate and refinedSum fits the duty budget by finite arithmetic | 6.1.1.3 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceWalkGrid2752, [RetainRefinedCapsProof2752](../../src/RetainRefinedCapsProof2752.lean) |
| 6.1.1.3.5 | measuredBound supplies the measured sum bound for dutyPrice | 6.1.1.3 | 6 | astra-w17 | low | S | [Uniform2754ChainRadiusProofJointShiftJoined](../../src/Uniform2754ChainRadiusProofJointShiftJoined.lean) |
| 6.1.2 | DirectNumerators for t=q−1 from final_sound.1 and 6.1.4 | 6.1 | 3 | astra-w17 | med | M | bramcohen/astra-w23-source 275c88ebb SourceNatural2752 |
| 6.1.2.1 | direct_checked turns DirectChecks into commonPairRow ≤ directLimit/2^512 | 6.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceNatural2752 |
| 6.1.2.1.1 | Substitute packedNat_eq, jointNat_eq and pooledNat_eq in PackedChecks | 6.1.2.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceCertificate2752 |
| 6.1.2.1.1.1 | SourceCertificate.certificate_iff extracts PackedChecks by List.all and Boolean conjunction | 6.1.2.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceCertificate2752 |
| 6.1.2.1.2 | sourceRow_le bounds commonPairRow via the upper prefix and terminal ranks | 6.1.2.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceDirectRow2752 |
| 6.1.2.1.2.1 | upper applies at 3≤q | 6.1.2.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceDirectRow2752 |
| 6.1.2.1.2.2 | ledger uses allRanks, HistU16B8N1.checked and positive scale 2^500 | 6.1.2.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceDirectRow2752 |
| 6.1.2.1.2.3 | commonPrefix_mono uses terminalNat_eq on sound nonzero starts and zero otherwise | 6.1.2.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceDirectRow2752 |
| 6.1.2.1.3 | direct_eq combines the three widths using source_sum and combine_three | 6.1.2.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceNatural2752 |
| 6.1.2.1.4 | directDen_pos by widthDen and three positive root units | 6.1.2.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceNatural2752 |
| 6.1.2.2 | All active direct conjuncts of finalRow by load | 6.1.2 | 3 | astra-w17 | med | S | [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.1 | q=3 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 5 | astra-w17 | med | S | bramcohen/astra-w23-source 275c88ebb SourceFinalDirect2752 probe |
| 6.1.2.2.2 | q=4 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.3 | q=5 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.4 | q=6 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.5 | q=7 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.6 | q=8 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.7 | q=9 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.8 | q=10 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.9 | q=11 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.10 | q=12 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.11 | q=13 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.12 | q=14 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.13 | q=15 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.14 | q=16 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.15 | q=17 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.16 | q=18 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.17 | q=19 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.18 | q=20 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.19 | q=21 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.20 | q=22 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.21 | q=23 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census f3a8c32e4 DirectGroupedPrefix2752 and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.22 | q=24 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 03914e392 DirectGroupedPrefix2752 extension and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.23 | q=25 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 03914e392 DirectGroupedPrefix2752 extension and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.24 | q=26 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 03914e392 DirectGroupedPrefix2752 extension and 9dab6cf43 DirectGroupedTransfer2752 (direct replay), [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.25 | q=27 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S | [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.2.2.26 | q=28 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S | [Uniform2754WorkerThreeGroupedPair2752](Uniform2754WorkerThreeGroupedPair2752.md) §5, [Uniform2752RetainAssembly](../../src/Uniform2752RetainAssembly.lean) |
| 6.1.3 | WalkNumerators for t=q−1 from final_sound.2 and 6.1.4 | 6.1 | 3 | astra-w17 | med | M | bramcohen/astra-w23-source 275c88ebb SourceNatural2752 |
| 6.1.3.1 | walk_checked converts WalkChecks to FixedUnit.total ≤ firstLimit | 6.1.3 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceNatural2752 |
| 6.1.3.1.1 | checkWidths_iff and certificate_iff unpack three checks at each active load | 6.1.3.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceCertificate2752 |
| 6.1.3.1.1.1 | Extract each width by the protected weights in the triple check | 6.1.3.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceCertificate2752 |
| 6.1.3.1.1.1.1 | separateWalk_eq follows by unionScore_eq and expansion of the three protected weights | 6.1.3.1.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceCertificate2752 |
| 6.1.3.1.2 | FixedUnit.content_score identifies each scoreContent with its total | 6.1.3.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceNatural2752 |
| 6.1.3.2 | All active finalWidths conjuncts by load and width | 6.1.3 | 3 | astra-w17 | med | S | [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.1 | q=6, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 5 | astra-w17 | med | S | bramcohen/astra-w23-source 275c88ebb SourceFinalWalk2752 probe and SourceCertificate2752 |
| 6.1.3.2.2 | q=6, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 5 | astra-w17 | med | S | bramcohen/astra-w23-source 275c88ebb SourceFinalWalk2752 probe and SourceCertificate2752 |
| 6.1.3.2.3 | q=6, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 5 | astra-w17 | med | S | bramcohen/astra-w23-source 275c88ebb SourceFinalWalk2752 probe and SourceCertificate2752 |
| 6.1.3.2.4 | q=7, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.5 | q=7, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.6 | q=7, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.7 | q=8, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.8 | q=8, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.9 | q=8, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.10 | q=9, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.11 | q=9, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.12 | q=9, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.13 | q=10, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.14 | q=10, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.15 | q=10, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.16 | q=11, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.17 | q=11, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.18 | q=11, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.19 | q=12, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.20 | q=12, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.21 | q=12, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.22 | q=13, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.23 | q=13, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.24 | q=13, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.25 | q=14, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.26 | q=14, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.27 | q=14, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.28 | q=15, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.29 | q=15, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.30 | q=15, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.31 | q=16, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.32 | q=16, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.33 | q=16, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.34 | q=17, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.35 | q=17, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.36 | q=17, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.37 | q=18, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.38 | q=18, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.39 | q=18, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.40 | q=19, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.41 | q=19, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.42 | q=19, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.43 | q=20, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.44 | q=20, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.45 | q=20, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.46 | q=21, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.47 | q=21, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.48 | q=21, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.49 | q=22, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.50 | q=22, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.51 | q=22, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.52 | q=23, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.53 | q=23, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.54 | q=23, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.55 | q=24, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.56 | q=24, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.57 | q=24, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.58 | q=25, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.59 | q=25, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.60 | q=25, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.61 | q=26, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.62 | q=26, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.63 | q=26, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.64 | q=27, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.65 | q=27, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.66 | q=27, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.67 | q=28, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.68 | q=28, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.3.2.69 | q=28, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w23-census 1eb567ed9 WalkReplay2752 (direct computation), [Uniform2754WorkerThreeWalkBill2752](Uniform2754WorkerThreeWalkBill2752.md), [RetainRefinedCaps2752](../../src/RetainRefinedCaps2752.lean) |
| 6.1.4 | final_sound transports the two sets of comparisons 6.1.2.2 and 6.1.3.2 to numeratorCertificate | 6.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceFinalCheck2752 |
| 6.1.4.1 | h of final_sound is finalCertificate=true by List.all over 28 rows | 6.1.4 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceFinalCheck2752 |
| 6.1.4.1.1 | q<3 skips both tests and q=3 through 5 skips the width test by reduction | 6.1.4.1 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceFinalCheck2752 |
| 6.1.4.2 | Transport by rewriting the following equalities in order | 6.1.4 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 |
| 6.1.4.2.1 | final_eq rewrites the certificate to scanCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 final_eq |
| 6.1.4.2.2 | scan_eq rewrites the certificate to selectedCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 scan_eq |
| 6.1.4.2.3 | selected_eq rewrites the certificate to zeroPeakCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 selected_eq |
| 6.1.4.2.4 | zeroPeak_eq rewrites the certificate to sliceCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 zeroPeak_eq |
| 6.1.4.2.5 | slice_eq rewrites the certificate to wordCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 slice_eq |
| 6.1.4.2.6 | word_eq rewrites the certificate to quickCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 word_eq |
| 6.1.4.2.7 | quick_eq rewrites the certificate to adaptiveCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 quick_eq |
| 6.1.4.2.8 | adaptiveCertificate_eq rewrites the certificate to centralCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 adaptiveCertificate_eq |
| 6.1.4.2.9 | central_eq rewrites the certificate to fusedCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 central_eq |
| 6.1.4.2.10 | fused_eq rewrites the certificate to reducedCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 fused_eq |
| 6.1.4.2.11 | reduced_eq rewrites the certificate to numeratorCertificate | 6.1.4.2 | 5 | astra-w17 | low | S | bramcohen/astra-w23-source 275c88ebb SourceLean2752 reduced_eq |
| 6.2 | joint gives 2^20·totalCost exactRows ≤ 2530580843 via ticketJoint at 4271/2 | 6 | 3 | astra-w17 | med | L | bramcohen/astra-w17-census 562a622af InteriorCaseMenu2752, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamJoint |
| 6.2.1 | Apply the varyingSource version of caseTicketJoint with checks and price at one kernel | 6.2 | 3 | astra-w17 | low | S | bramcohen/astra-w17-census bcf1e7b31 InteriorFrontMenu2752, bramcohen/astra-w17-census 562a622af InteriorCaseMenu2752 |
| 6.2.1.1 | Apply the unroundedJoint argument with a separate source per case | 6.2.1 | 3 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamJoint, bramcohen/astra-w17-census 4d05fa2d0 InteriorCaseMenu2752 |
| 6.2.1.1.1 | Use the unroundedPair calculation with the matching source and SourceCheck.bound for each case | 6.2.1.1 | 3 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamJoint, bramcohen/astra-w17-census 4d05fa2d0 InteriorCaseMenu2752 |
| 6.2.1.1.1.1 | Uniform2752InteriorJointPaths.Family.cover gives the simultaneous path cover from family fields | 6.2.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752InteriorJointPaths](../../src/Uniform2752InteriorJointPaths.lean) |
| 6.2.1.1.1.2 | ParamSource.tapeFacts supplies the actual first failure date, first book and slot facts | 6.2.1.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamSource |
| 6.2.1.1.1.2.1 | firstLimit gives triple lower date 5−k from minimality | 6.2.1.1.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamTriple |
| 6.2.1.1.1.2.2 | bookFirst combines large arcs with clipped legal small tuples | 6.2.1.1.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamBook |
| 6.2.1.1.1.2.3 | bookSlotFacts uses completeAtLoad for the late tariff keys | 6.2.1.1.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamBook |
| 6.2.1.1.1.2.3.1 | completeEverywhere by distinct base-five keys under bounded splitting | 6.2.1.1.1.2.3 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamComplete |
| 6.2.1.1.1.3 | fromTickets fixes near placement and any compulsory arrival from the least occupying helper | 6.2.1.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamPlace |
| 6.2.1.1.1.3.1 | actualLabels obtains term-indexed witnesses without assuming at most four sites | 6.2.1.1.1.3 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamLabels |
| 6.2.1.1.1.3.2 | Classify first oriented turn into direct, outer, entry or arrival by finite frame cases | 6.2.1.1.1.3 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamPlace |
| 6.2.1.1.2 | exactTotal adds spill to the once-scaled selected sum | 6.2.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamJoint |
| 6.2.1.1.2.1 | spill_ceil_sum gives 3752528 ticks | 6.2.1.1.2 | 6 | astra-w17 | low | S | [Uniform2752InteriorFoldSpill](../../src/Uniform2752InteriorFoldSpill.lean) |
| 6.2.1.1.2.2 | (4271·2^19−3752528)·256 = 572283269120 | 6.2.1.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamJoint |
| 6.2.1.1.3 | joint_of_rows consumes the Helpers cover and the two price families | 6.2.1.1 | 6 | astra-w17 | low | S | [Uniform2752InteriorFoldRows](../../src/Uniform2752InteriorFoldRows.lean), [Uniform2752InteriorFoldHelpers](../../src/Uniform2752InteriorFoldHelpers.lean) |
| 6.2.1.1.3.1 | Helpers.h₁ bounds the first exception set | 6.2.1.1.3 | 6 | astra-w17 | low | S | [Uniform2752InteriorFoldRows](../../src/Uniform2752InteriorFoldRows.lean), [Uniform2752InteriorFoldHelpers](../../src/Uniform2752InteriorFoldHelpers.lean) |
| 6.2.1.1.3.2 | Helpers.h₂ bounds the second exception set | 6.2.1.1.3 | 6 | astra-w17 | low | S | [Uniform2752InteriorFoldRows](../../src/Uniform2752InteriorFoldRows.lean), [Uniform2752InteriorFoldHelpers](../../src/Uniform2752InteriorFoldHelpers.lean) |
| 6.2.1.1.3.3 | Helpers.h₃ bounds the third exception set | 6.2.1.1.3 | 6 | astra-w17 | low | S | [Uniform2752InteriorFoldRows](../../src/Uniform2752InteriorFoldRows.lean), [Uniform2752InteriorFoldHelpers](../../src/Uniform2752InteriorFoldHelpers.lean) |
| 6.2.1.1.3.4 | Helpers.h₄ bounds the fourth exception set | 6.2.1.1.3 | 6 | astra-w17 | low | S | [Uniform2752InteriorFoldRows](../../src/Uniform2752InteriorFoldRows.lean), [Uniform2752InteriorFoldHelpers](../../src/Uniform2752InteriorFoldHelpers.lean) |
| 6.2.1.1.3.5 | Helpers.cover gives the event inclusion | 6.2.1.1.3 | 6 | astra-w17 | low | S | [Uniform2752InteriorFoldRows](../../src/Uniform2752InteriorFoldRows.lean), [Uniform2752InteriorFoldHelpers](../../src/Uniform2752InteriorFoldHelpers.lean) |
| 6.2.1.1.3.6 | spill_ceil supplies the spill component by pair | 6.2.1.1.3 | 6 | astra-w17 | low | S | [Uniform2752InteriorFoldSpill](../../src/Uniform2752InteriorFoldSpill.lean) |
| 6.2.1.2 | SourceCheck.bound derives each averaged fibre bound via Certificate | 6.2.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamCheck |
| 6.2.1.2.1 | sourceSlices converts Quoted by guardStrings with physical offsets | 6.2.1.2 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamCheck |
| 6.2.1.2.1.1 | TokenSlice.bound via slice_bound and Histories.paid after prefix pruning | 6.2.1.2.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamSlice |
| 6.2.1.2.1.1.1 | Geometry.toPrefix uses localBudget and latest_spec for free sites and recorded incoming edges | 6.2.1.2.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamPrefix |
| 6.2.1.2.1.1.2 | The empty support case pays zero by inactive with nonnegative weights | 6.2.1.2.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorHistoryCertificate |
| 6.2.1.2.2 | PhysicalDate.check gives a checked row from Ends, EntryFit, MixFit and b<11 | 6.2.1.2 | 6 | astra-w17 | low | S | [Uniform2752InteriorBandPhysicalDate](../../src/Uniform2752InteriorBandPhysicalDate.lean) |
| 6.2.1.2.3 | Uniform2752InteriorBandProgramSound.BandProof.bound prices the trace sum | 6.2.1.2 | 6 | astra-w17 | low | S | [Uniform2752InteriorBandProgramSound](../../src/Uniform2752InteriorBandProgramSound.lean) |
| 6.2.2 | For each k, load and selected case supply SourceCheck on varyingSource with the corrected late marks | 6.2 | 3 | astra-w17 | high | L | bramcohen/astra-w17-census bcf1e7b31 InteriorFrontMenu2752, bramcohen/astra-w17-census 562a622af InteriorCaseMenu2752, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamCheck |
| 6.2.2.1 | Choose the endpoint by case, entering count and flag before selecting descriptions | 6.2.2 | 3 | astra-w17 | med | M | bramcohen/astra-w17-census bcf1e7b31 InteriorFrontMenu2752, bramcohen/astra-w17-census 562a622af InteriorCaseMenu2752, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamCheck |
| 6.2.2.1.1 | menuExact recovers legal length and clipping identity for arbitrary rate on interiorD | 6.2.2.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamMenu |
| 6.2.2.1.1.1 | menuRoom by injecting large arcs and any legal small tuple into Fin q | 6.2.2.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamCapacity |
| 6.2.2.1.1.2 | loopLegal preserves size and demand bounds by induction on the remaining fuel | 6.2.2.1.1 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamMenu |
| 6.2.2.1.2 | The menu-independent base key permits a different rate in each case at zero cost | 6.2.2.1 | 3 | astra-w17 | med | M | bramcohen/astra-w17-census 4d05fa2d0 InteriorCaseMenu2752 |
| 6.2.2.1.2.1 | The triple bit, failure date and measured exit counts give a menu-independent descKey | 6.2.2.1.2 | 3 | astra-w17 | low | S | bramcohen/astra-w17-census 562a622af InteriorCaseMenu2752 |
| 6.2.2.1.2.2 | PathKey.unique selects the matching case on a valid draw | 6.2.2.1.2 | 6 | astra-w17 | low | S | [Uniform2752InteriorBandPartition](../../src/Uniform2752InteriorBandPartition.lean) |
| 6.2.2.1.2.3 | DrawData.key_of_mass keeps all nonzero mass on the base key | 6.2.2.1.2 | 6 | astra-w17 | low | S | [Uniform2752InteriorJointPaths](../../src/Uniform2752InteriorJointPaths.lean) |
| 6.2.2.1.2.4 | The matching schedule covers by Source.covers and other schedules are nonnegative | 6.2.2.1.2 | 3 | astra-w17 | low | S | bramcohen/astra-w17-census 562a622af InteriorCaseMenu2752 |
| 6.2.2.1.2.5 | Exchange finite sums with the two averages and use SourceCheck.bound per case | 6.2.2.1.2 | 3 | astra-w17 | low | S | bramcohen/astra-w17-census 562a622af InteriorCaseMenu2752 |
| 6.2.2.1.3 | Each chosen menu agrees with the tuned small-marker prescription on supported lists | 6.2.2.1 | 3 | astra-w17 | med | M | bramcohen/w12-band-recheck c670cf485 BandProofRecheck2752, [InteriorHistory2752](InteriorHistory2752.md) §5 |
| 6.2.2.1.3.1 | Filter at each marker by supported date and rank plus center deduction strictly below q | 6.2.2.1.3 | 4 | astra-w17 | med | S | bramcohen/w12-band-recheck c670cf485 BandProofRecheck2752, [InteriorHistory2752](InteriorHistory2752.md) §5 |
| 6.2.2.1.3.2 | Keep coverage unfiltered and compare only the supported ordered lists in grid_sweep | 6.2.2.1.3 | 3 | astra-w17 | med | S | bramcohen/w12-band-recheck c670cf485 BandProofRecheck2752, [InteriorHistory2752](InteriorHistory2752.md) §5 |
| 6.2.2.2 | Fix SourceCheck.p, rate, w, phys, H and firstDate from matrixInputs and physical draw | 6.2.2 | 3 | astra-w17 | med | M | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.2.1 | atDate by firstDate=c.date/4 with c.date<28 | 6.2.2.2 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.2.2 | pos by guard rate numerators and positive divisors | 6.2.2.2 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.2.3 | nn on all eleven steps by nonnegative row weights including inactive states | 6.2.2.2 | 3 | astra-w17 | med | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.2.4 | ends for reversed block list and guardRate | 6.2.2.2 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.2.4.1 | blocks length equals 11 by list construction | 6.2.2.2.4 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.2.4.2 | rows by checking mix lengths against width at reversed index | 6.2.2.2.4 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.2.4.3 | initial equals binomial u q by evaluating the starting vector | 6.2.2.2.4 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.2.4.4 | T0 terminal vector covers guard at zero by component comparisons | 6.2.2.2.4 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.2.4.5 | T4 terminal vector covers guard at four by component comparisons | 6.2.2.2.4 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.1, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.3 | fit at DEN_FOLD for every stored mode and position | 6.2.2 | 3 | astra-w17 | med | M | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.3, bramcohen/w12-band-recheck c670cf485 BandProofRecheck2752 |
| 6.2.2.3.1 | Response.fits_of_overflow bounds physical coefficients by stored entries | 6.2.2.3 | 6 | astra-w17 | low | S | [Uniform2752InteriorBandResponse](../../src/Uniform2752InteriorBandResponse.lean) |
| 6.2.2.3.2 | Verify absence of overflow on all installed block inputs | 6.2.2.3 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 0b22076db InteriorEntryChecks2752, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.3, bramcohen/w12-band-recheck c670cf485 BandProofRecheck2752 |
| 6.2.2.4 | mix at FRONT=2^231 for first-date rows | 6.2.2 | 3 | astra-w17 | med | L | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2, [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.4.1 | Bound the first-date profile sums at fixed h and near age by the common H quote | 6.2.2.4 | 3 | astra-w17 | med | M | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2, [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.4.1.1 | Check integer shard shares 65535·N ≤ t·d·H including zero H | 6.2.2.4.1 | 3 | astra-w17 | med | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2, [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.4.1.2 | Sum additive shares consistently across columns before the competing-profile maximum | 6.2.2.4.1 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2, [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.4.1.3 | Check total share per key against the 257/256 allowance by integer comparison | 6.2.2.4.1 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2, [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.4.2 | Compare the unscaled H table with stored mixes for all flags and destinations | 6.2.2.4 | 3 | astra-w17 | med | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2, [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.5 | slices produce finite alphabets and Quoted on every supported trace | 6.2.2 | 3 | astra-w17 | high | L | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §§1–6, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.1 | Quoted.code partitions each draw by a finite block string at every trace index | 6.2.2.5 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §1, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §3 |
| 6.2.2.5.1.1 | Read ordered exits, masks, first markers and guard offsets from the actual tapes | 6.2.2.5.1 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §1, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §3 |
| 6.2.2.5.1.2 | Strip exactly the compulsory label when present and retain the order of every extra | 6.2.2.5.1 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §1, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §3 |
| 6.2.2.5.1.3 | Check 6032 State addresses and corrected marks at both late blocks | 6.2.2.5.1 | 5 | astra-w17 | low | S | bramcohen/astra-w17-tail-mark 28d1f6740 Uniform2752InteriorHistoryTrace, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorHistoryTrace, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.5.2 | Quoted.law gives nonnegative weight and an upper price for each finite alphabet | 6.2.2.5 | 3 | astra-w17 | med | M | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamStrings, [InteriorHistory2752](InteriorHistory2752.md) §6 |
| 6.2.2.5.2.1 | Empty extra string has one term and denominator one by emptyRow | 6.2.2.5.2 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamStrings, [InteriorHistory2752](InteriorHistory2752.md) §6 |
| 6.2.2.5.2.2 | mandatoryRow leaves the compulsory factor outside the rank product and divisor | 6.2.2.5.2 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamStrings, [InteriorHistory2752](InteriorHistory2752.md) §6 |
| 6.2.2.5.2.3 | ordinaryRow charges the first extra separately and uses the remaining tail | 6.2.2.5.2 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamStrings, [InteriorHistory2752](InteriorHistory2752.md) §6 |
| 6.2.2.5.2.4 | Check cap on each digit and nonnegative factors of all three laws | 6.2.2.5.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 0b22076db InteriorEntryChecks2752, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamStrings, [InteriorHistory2752](InteriorHistory2752.md) §6 |
| 6.2.2.5.3 | Quoted.fit gives law.price ≤ rowWeight at each index | 6.2.2.5 | 3 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.5.3.1 | Identify the entry flag, center count, previous band and next mark | 6.2.2.5.3 | 3 | astra-w17 | med | M | bramcohen/astra-w17-census 562a622af InteriorTailMark2752, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorHistoryTrace |
| 6.2.2.5.3.1.1 | Evaluate addr on the supported trace and check transition indexing | 6.2.2.5.3.1 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorTailMark2752, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorHistoryTrace |
| 6.2.2.5.3.2 | Compare the joint law including multiplicities with each stored ordinary and first contribution | 6.2.2.5.3 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.5.3.2.1 | Encode local strings in stable date order with factor 1 divided by the product of dated factorials | 6.2.2.5.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.5.3.2.2 | At fixed multiplicities transport simultaneous runs and masks by the stable sorting permutation | 6.2.2.5.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.5.3.2.3 | Use m! divided by the dated factorials only in the sum bound | 6.2.2.5.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.5.4 | Quoted.price for each string, initial subset of specified cardinality and offsets | 6.2.2.5 | 3 | astra-w17 | high | L | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §§1–6, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1 | Construct TokenSlice.ofRecords on the entire splitDraw fibre | 6.2.2.5.4 | 3 | astra-w17 | high | L | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §§1–4, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.1 | Histories plan and src for all roots, terms, incoming heads and tails | 6.2.2.5.4.1 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §§1–4, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.1.1 | Enumerate supported configurations and labels in tape order | 6.2.2.5.4.1.1 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §§1–4, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.1.2 | pos from the local base formula | 6.2.2.5.4.1.1 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §§1–4, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.1.3 | unique recovers the record from fixed terms and labels on present sites | 6.2.2.5.4.1.1 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 931573321 InteriorRecordPorts2752, [InteriorHistory2752](InteriorHistory2752.md) §1, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.1.3.1 | Recover late witnesses indexed by actual term markers when the legacy field is empty | 6.2.2.5.4.1.1.3 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 931573321 InteriorRecordPorts2752, [InteriorHistory2752](InteriorHistory2752.md) §1, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.2 | fallback label exists since q≥4 and nn follows by nonnegative common factors | 6.2.2.5.4.1 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §§1–4, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.3 | cover by grouping every contributing description into its actual history without dropping multiplicity | 6.2.2.5.4.1 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 931573321 InteriorRecordPorts2752, [InteriorHistory2752](InteriorHistory2752.md) §1, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) counting |
| 6.2.2.5.4.1.3.1 | Check preimages with repeated marker sites, suppressed edges and guard permutations | 6.2.2.5.4.1.3 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 931573321 InteriorRecordPorts2752, [InteriorHistory2752](InteriorHistory2752.md) §1, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) counting, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.4 | positive bounds normalized history mass via TapePrice.intervals | 6.2.2.5.4.1 | 3 | astra-w17 | high | L | [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.1 | inj gives distinct active labels per digit vector and nn bounds tests below by zero | 6.2.2.5.4.1.4 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.1.1 | Check disjoint active roles and group repeated uses of the same helper into one vector | 6.2.2.5.4.1.4.1 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.2 | vectors gives pointwise factorization after splitAll | 6.2.2.5.4.1.4 | 3 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §§1–2, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §3 |
| 6.2.2.5.4.1.4.2.1 | Index actual histories before dropping case and string tests for the product upper bound | 6.2.2.5.4.1.4.2 | 3 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §§1–2, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §3 |
| 6.2.2.5.4.1.4.3 | turns gives OriginalCover on disjoint bit intervals per helper | 6.2.2.5.4.1.4 | 3 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.3.1 | Check interval endpoints, shared turn, last record, guard and any empty interval | 6.2.2.5.4.1.4.3 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.4 | owners separates the owner tests from the remaining column average | 6.2.2.5.4.1.4 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.4.1 | Check per-label thresholds against splitOwners projections | 6.2.2.5.4.1.4.4 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.5 | factors covers the averaged product scaled by u^q·2^200 | 6.2.2.5.4.1.4 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.5.1 | Verify cancellation of initial, digit, turn and path denominators on all supported types | 6.2.2.5.4.1.4.5 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw, bramcohen/w2-joint-closure-fix 70e4d7406 §3 |
| 6.2.2.5.4.1.4.5.1.1 | The first alphabet carries the target owner and turn word with weight 1/(u·2^44) | 6.2.2.5.4.1.4.5.1 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.5.1.2 | Initial owner means times u^q leave (u−1)^(q−c₀) | 6.2.2.5.4.1.4.5.1 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.5.1.3 | Unused helper columns and unused interval coordinates integrate to one | 6.2.2.5.4.1.4.5.1 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.5.1.4 | Pay the near bit and each joining turn exactly once | 6.2.2.5.4.1.4.5.1 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.5.1.5 | Zero support has an empty record certificate and zero common factor | 6.2.2.5.4.1.4.5.1 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, [InteriorHistory2752](InteriorHistory2752.md) §2, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamDraw |
| 6.2.2.5.4.1.4.6 | Price terminal offsets by strict mask growth | 6.2.2.5.4.1.4 | 3 | astra-w17 | med | M | bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.5.4.1.4.6.1 | supportedOffset maps a positive guard request into a permitted offset | 6.2.2.5.4.1.4.6 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamOffset |
| 6.2.2.5.4.1.4.6.2 | guard_fit bounds the total guard quote at a good terminal | 6.2.2.5.4.1.4.6 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamGuard |
| 6.2.2.5.4.1.4.6.3 | Identify the finite physical column law with the six offsets and 1020-word count | 6.2.2.5.4.1.4.6 | 5 | astra-w17 | med | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamMean and ParamTranslate, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.5.4.1.4.6.3.1 | Source.labels gives the injection of terminal center and guard indices | 6.2.2.5.4.1.4.6.3 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamMean and ParamTranslate, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.5.4.1.4.6.3.2 | Source.actualScore moves the strict test to zero target offset via mask_at | 6.2.2.5.4.1.4.6.3 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamMean and ParamTranslate, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.5.4.1.4.6.3.3 | restrictPrice eliminates unused helper columns | 6.2.2.5.4.1.4.6.3 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamMean and ParamTranslate, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.5.4.1.4.6.3.4 | meanPrice gives orderedCount divided by 1020^(1+c+h) | 6.2.2.5.4.1.4.6.3 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamMean and ParamTranslate, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.5.4.1.4.6.3.5 | projectedCost introduces the scaled guard price for h<5 | 6.2.2.5.4.1.4.6.3 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamMean and ParamTranslate, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.5.4.1.4.6.4 | Include the reciprocal factorial of the ordered guard tuple exactly once | 6.2.2.5.4.1.4.6 | 5 | astra-w17 | med | S | bramcohen/astra-w22-interior 5efba78c4 projectedCost, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.5.4.1.5 | h supplies Model.Hyp for actual roots | 6.2.2.5.4.1 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §§4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.5.1 | B0 from denominator 2048 | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §§4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.5.2 | κ0 by nonnegative term weights | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §§4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.5.3 | δ0 by nonnegative edge charges | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §§4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.5.4 | a0 by nonnegative selection factors | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §§4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.5.5 | Y0 by separating unrooted sites | 6.2.2.5.4.1.5 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §§4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.5.6 | mon by the root tag of each monomial site | 6.2.2.5.4.1.5 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §§4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.5.7 | sel bounds all terms containing a fixed set of sites | 6.2.2.5.4.1.5 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §§4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.5.7.1 | Layout.priced_sel at the physical slot layout | 6.2.2.5.4.1.5.7 | 6 | astra-w17 | low | S | [Uniform2752InteriorBandPricedSel](../../src/Uniform2752InteriorBandPricedSel.lean) |
| 6.2.2.5.4.1.5.7.2 | Check selection at first, late and empty sites with installed tariff keys | 6.2.2.5.4.1.5.7 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 6585a39f4 InteriorTariffKeys2752, [InteriorHistory2752](InteriorHistory2752.md) §§4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.6 | geom supplies Geometry for every compatible prefix | 6.2.2.5.4.1 | 3 | astra-w17 | high | L | [InteriorHistory2752](InteriorHistory2752.md) §3, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamSweep |
| 6.2.2.5.4.1.6.1 | den by normalization to 2048 | 6.2.2.5.4.1.6 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §3, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamSweep |
| 6.2.2.5.4.1.6.2 | inj orders present sites by date, role and tie index | 6.2.2.5.4.1.6 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §3, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamSweep |
| 6.2.2.5.4.1.6.3 | last identifies the most recent equal label at every charged head | 6.2.2.5.4.1.6 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §3, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamSweep |
| 6.2.2.5.4.1.6.3.1 | Check tail precedes the head and no intervening equal label survives | 6.2.2.5.4.1.6.3 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §3, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamSweep |
| 6.2.2.5.4.1.6.4 | Build Seeded at each extendible free site, including first use after an initial divergence | 6.2.2.5.4.1.6 | 3 | astra-w17 | high | L | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.1 | enough counts d exclusions in E | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.2 | live requires 1024 < u·2^s and the resulting basic price ≥ q | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.3 | bill equals max(L−d,0)+A at each site | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.4 | The main and separate exit surcharges are nonnegative | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorHistoryLocal |
| 6.2.2.5.4.1.6.4.5 | allow sums the allowances within A | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.6 | avoid excludes E uniformly over agreeing extensions | 6.2.2.5.4.1.6.4 | 4 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §3, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) prefix estimates |
| 6.2.2.5.4.1.6.4.6.1 | Check excluded labels remain determined when only prefix labels are fixed | 6.2.2.5.4.1.6.4.6 | 4 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §3, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) prefix estimates |
| 6.2.2.5.4.1.6.4.7 | Price each base by fresh, unit or an allowed exit including initial divergence | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | M | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, [InteriorHistory2752](InteriorHistory2752.md) §2 |
| 6.2.2.5.4.1.6.4.7.1 | Check suppressed incoming edges, owners and exits for each site type | 6.2.2.5.4.1.6.4.7 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, [InteriorHistory2752](InteriorHistory2752.md) §2 |
| 6.2.2.5.4.1.6.4.8 | Use seededSite with maxima over finite history fibres even for initial runs | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | M | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.8.1 | Choose one witness of maximum D.base per label exceeding the fresh and unit bounds | 6.2.2.5.4.1.6.4.8 | 3 | astra-w17 | low | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.8.2 | cost_support localizes every high exit to lag ten or guard lag nine | 6.2.2.5.4.1.6.4.8 | 6 | astra-w17 | low | S | [Uniform2752InteriorBandExitPiece](../../src/Uniform2752InteriorBandExitPiece.lean) |
| 6.2.2.5.4.1.6.4.8.3 | same_block places both lags in the same exitBlock | 6.2.2.5.4.1.6.4.8 | 6 | astra-w17 | low | S | [Uniform2752InteriorBandExitBudget](../../src/Uniform2752InteriorBandExitBudget.lean) |
| 6.2.2.5.4.1.6.4.8.4 | limit by image cardinality of tokens exiting in that block and adjusted_le | 6.2.2.5.4.1.6.4.8 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.8.5 | record follows from initial or earlier prescribing labels fixed by the prefix | 6.2.2.5.4.1.6.4.8 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.8.6 | lag from the reachable release bound with threshold ten or nine at guard | 6.2.2.5.4.1.6.4.8 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.8.7 | only and near by the unique separate first marker and its age restriction | 6.2.2.5.4.1.6.4.8 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.8.8 | hit uses exclusion and Fresh.Priced from the chosen maximum | 6.2.2.5.4.1.6.4.8 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.6.4.8.9 | Fresh.allowance gives extra plus exitUnit for the two exit options | 6.2.2.5.4.1.6.4.8 | 5 | astra-w17 | low | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorHistoryLocal |
| 6.2.2.5.4.1.6.4.8.10 | Check width, hs, guard, hj, hu, hw, hz and a fallback label at q≥4 | 6.2.2.5.4.1.6.4.8 | 3 | astra-w17 | low | S | bramcohen/astra-w17-census 562a622af InteriorPrefixExit2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamSweep |
| 6.2.2.5.4.1.7 | hit gives nonnegative p bounded by recorded charge plus base | 6.2.2.5.4.1 | 3 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §§2,4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.7.1 | Check the split for forced, extra, near-shared and guard requests | 6.2.2.5.4.1.7 | 3 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §§2,4–5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.8 | b0 and budget bound Model.total by cap | 6.2.2.5.4.1 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) staged |
| 6.2.2.5.4.1.8.1 | Check nonnegative basic budgets for all free sites | 6.2.2.5.4.1.8 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) staged |
| 6.2.2.5.4.1.8.2 | Use fast_transport and site_bill inside physical_bill with the full numerical directFee | 6.2.2.5.4.1.8 | 3 | astra-w17 | low | S | [Uniform2752InteriorBandPhysicalBill](../../src/Uniform2752InteriorBandPhysicalBill.lean), [InteriorHistory2752](InteriorHistory2752.md) §5 |
| 6.2.2.5.4.1.8.2.1 | Cert and Positive for installed tables by checking rates and prices | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 2db99ecbc InteriorRateCertificates2752, [Uniform2752InteriorBandPhysicalBill](../../src/Uniform2752InteriorBandPhysicalBill.lean), [InteriorHistory2752](InteriorHistory2752.md) §5 |
| 6.2.2.5.4.1.8.2.2 | shape by length eight and first by the first date index | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | low | S | [Uniform2752InteriorBandPhysicalBill](../../src/Uniform2752InteriorBandPhysicalBill.lean), [InteriorHistory2752](InteriorHistory2752.md) §5 |
| 6.2.2.5.4.1.8.2.3 | cert checks Certified on each installed table | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 2db99ecbc InteriorRateCertificates2752, [Uniform2752InteriorBandPhysicalBill](../../src/Uniform2752InteriorBandPhysicalBill.lean), [InteriorHistory2752](InteriorHistory2752.md) §5 |
| 6.2.2.5.4.1.8.2.4 | date and guard from the site role, live by checking the active date | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | med | S | [Uniform2752InteriorBandPhysicalBill](../../src/Uniform2752InteriorBandPhysicalBill.lean), [InteriorHistory2752](InteriorHistory2752.md) §5 |
| 6.2.2.5.4.1.8.2.5 | real and endpt from tape positions and terminal offsets | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | med | M | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamOffset, [Uniform2752InteriorBandTargetSite](../../src/Uniform2752InteriorBandTargetSite.lean) |
| 6.2.2.5.4.1.8.2.5.1 | Check guard offset lies between 512 and 1537 | 6.2.2.5.4.1.8.2.5 | 3 | astra-w17 | med | S | bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamOffset, [Uniform2752InteriorBandTargetSite](../../src/Uniform2752InteriorBandTargetSite.lean) |
| 6.2.2.5.4.1.8.2.6 | Use direct only at offsets 10–19 and cover quote plus separate exitUnit once by directFee | 6.2.2.5.4.1.8.2 | 4 | astra-w17 | med | M | [review](InteriorHistoryReview2752.md) staged |
| 6.2.2.5.4.1.8.2.6.1 | Compare installed first sharing and direct schedules | 6.2.2.5.4.1.8.2.6 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 2db99ecbc InteriorRateCertificates2752, [Uniform2752InteriorBandPhysicalBill](../../src/Uniform2752InteriorBandPhysicalBill.lean), [InteriorHistory2752](InteriorHistory2752.md) §5 |
| 6.2.2.5.4.1.8.2.7 | Supply enabled earlier lags and injective ports at donating roots below 36 | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 931573321 InteriorRecordPorts2752, [Uniform2752InteriorBandPhysicalBill](../../src/Uniform2752InteriorBandPhysicalBill.lean), bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752 |
| 6.2.2.5.4.1.8.2.7.1 | Give each ordinary donor a distinct Bool or Key port and omit non-donating late roots | 6.2.2.5.4.1.8.2.7 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 931573321 InteriorRecordPorts2752, [Port](../../src/Uniform2752InteriorBandGross.lean), [transport](InteriorHistory2752.md) §5 |
| 6.2.2.5.4.1.8.2.7.2 | Use the matching selection-vector bound after removing the first root from transport | 6.2.2.5.4.1.8.2.7 | 3 | astra-w17 | med | M | bramcohen/astra-w17-census 931573321 InteriorRecordPorts2752, [transport](InteriorHistory2752.md) §5 |
| 6.2.2.5.4.1.8.3 | Pass from site and selection bounds to the full Model.total budget | 6.2.2.5.4.1.8 | 4 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) staged |
| 6.2.2.5.4.1.8.3.1 | Check the matching elimination hypotheses for the actual root and donor sets | 6.2.2.5.4.1.8.3 | 4 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §5, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) staged |
| 6.2.2.5.4.1.9 | price gives common·cap ≤ cost | 6.2.2.5.4.1 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §6, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.1.9.1 | Compare normalized matching, rank and guard factors on installed rows | 6.2.2.5.4.1.9 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 585245611 InteriorStrictGuard2752, [InteriorHistory2752](InteriorHistory2752.md) §6, [InteriorHistoryReview2752](InteriorHistoryReview2752.md) |
| 6.2.2.5.4.2 | Bound cost by (u−1)^(q−initial) times guardCost times the string weights | 6.2.2.5.4 | 3 | astra-w17 | high | M | bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamPayment |
| 6.2.2.5.4.2.1 | Check the handoff to product weights before summing initial choices and offsets | 6.2.2.5.4.2 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census 1f7e467e9 InteriorStringFibre2752, bramcohen/astra-w22-interior 5efba78c4 InteriorSeeded2752, bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamPayment |
| 6.2.2.6 | first gives PhysicalDate for the once-scaled program at firstDate | 6.2.2 | 3 | astra-w17 | high | L | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2 |
| 6.2.2.6.1 | addr has zero change at entry and the correct flag and center count | 6.2.2.6 | 3 | astra-w17 | med | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2 |
| 6.2.2.6.2 | atB looks up block 10−b with b=firstDate | 6.2.2.6 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2 |
| 6.2.2.6.3 | nd by checking flag distinctness | 6.2.2.6 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2 |
| 6.2.2.6.4 | hf by flag membership | 6.2.2.6 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2 |
| 6.2.2.6.5 | fst by checking the first block indicator | 6.2.2.6 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2 |
| 6.2.2.6.6 | hc by center count ≤28 | 6.2.2.6 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2 |
| 6.2.2.6.7 | r0 by nonnegative rates on alternatives | 6.2.2.6 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2 |
| 6.2.2.6.8 | cap puts all alternative rates below H using the same scaling as 6.2.2.4 | 6.2.2.6 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census bcf1e7b31 InteriorFrontMenu2752, [InteriorLoadBound2752](InteriorLoadBound2752.md), [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.6.8.1 | Check passage from the physical menu to the tuned first-date samples | 6.2.2.6.8 | 3 | astra-w17 | high | M | bramcohen/astra-w17-census bcf1e7b31 InteriorFrontMenu2752, [InteriorLoadBound2752](InteriorLoadBound2752.md), [InteriorHandoff2752](InteriorHandoff2752.md), bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorParamMenu |
| 6.2.2.6.8.2 | Recover entering count and flag from menu-independent fill fields | 6.2.2.6.8 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census bcf1e7b31 InteriorFrontMenu2752, [InteriorLoadBound2752](InteriorLoadBound2752.md), [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.6.8.3 | Bound the residual rank factors at a fixed legal endpoint list | 6.2.2.6.8 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census bcf1e7b31 InteriorFrontMenu2752, [InteriorLoadBound2752](InteriorLoadBound2752.md), [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.6.8.4 | Coordinatewise maximum at the tuned endpoint is preserved by wmix and vmax | 6.2.2.6.8 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census bcf1e7b31 InteriorFrontMenu2752, [InteriorLoadBound2752](InteriorLoadBound2752.md), [InteriorHandoff2752](InteriorHandoff2752.md) |
| 6.2.2.6.9 | steps produces PhysicalStep for every ChangeSource | 6.2.2.6 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.6.9.1 | stored checks mode and operator membership | 6.2.2.6.9 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.6.9.2 | nn checks nonnegative transition weights | 6.2.2.6.9 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.6.9.3 | cost bounds sidePair at every position by the corresponding PhysicalRow | 6.2.2.6.9 | 3 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.6.9.3.1 | Compare marked and unmarked totals after summing all same-destination transitions | 6.2.2.6.9.3 | 3 | astra-w17 | high | M | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.6.9.4 | link checks next change and shifted flag on nonzero transitions | 6.2.2.6.9 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2 |
| 6.2.2.6.10 | up bounds the scaled weight by scale times the alternative mixture | 6.2.2.6 | 3 | astra-w17 | high | M | [InteriorJointReview2752](InteriorJointReview2752.md), bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorHistoryProgram |
| 6.2.2.6.10.1 | Apply 257/256 exactly once at the first block in the product | 6.2.2.6.10 | 4 | astra-w17 | high | M | [InteriorJointReview2752](InteriorJointReview2752.md), bramcohen/astra-w22-interior 5efba78c4 Uniform2752InteriorHistoryProgram |
| 6.2.2.6.11 | inactive uses dead when every outgoing weight vanishes | 6.2.2.6 | 3 | astra-w17 | med | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.3.2 |
| 6.2.2.7 | other gives PhysicalDate away from the first block with repaired marks | 6.2.2 | 3 | astra-w17 | med | L | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.1 | addr gives current change, flag and center count | 6.2.2.7 | 3 | astra-w17 | med | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.2 | atB checks the reversed index for each ordinary block | 6.2.2.7 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.3 | nd checks distinct flags | 6.2.2.7 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.4 | hf checks stored flag membership | 6.2.2.7 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.5 | ord checks the first indicator is false | 6.2.2.7 | 3 | astra-w17 | low | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.6 | unique checks distinct alternative change keys | 6.2.2.7 | 3 | astra-w17 | med | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.7 | src selects plain, local or carried ChangeSource | 6.2.2.7 | 3 | astra-w17 | med | S | [InteriorJointReview2752](InteriorJointReview2752.md) terminal correction |
| 6.2.2.7.8 | plain at change zero uses the default operator and continuation | 6.2.2.7 | 3 | astra-w17 | med | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.9 | step supplies PhysicalStep for this source | 6.2.2.7 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.9.1 | stored checks default or local operator | 6.2.2.7.9 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.9.2 | nn for ordinary weights by direct arithmetic | 6.2.2.7.9 | 3 | astra-w17 | low | S | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.9.3 | cost bounds both components of the ordinary sidePair | 6.2.2.7.9 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.9.3.1 | Check all mark and destination fibres including carried changes | 6.2.2.7.9.3 | 3 | astra-w17 | med | M | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.9.4 | link preserves the correct next change and shifted flag | 6.2.2.7.9 | 3 | astra-w17 | med | S | [InteriorHistory2752](InteriorHistory2752.md) §6, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.10 | up compares ordinary row weights with the scaled physical step | 6.2.2.7 | 3 | astra-w17 | med | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.10.1 | Check scale and index for all nonzero weights | 6.2.2.7.10 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 0b22076db InteriorEntryChecks2752, bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.11 | inactive uses dead outside the ordinary support | 6.2.2.7 | 3 | astra-w17 | med | S | bramcohen/w2-joint-closure-fix 70e4d7406 InteriorJointClosureFix2752 §2, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.12 | Match the late tags with the corrected trace and carry the change through fibre payment | 6.2.2.7 | 3 | astra-w17 | med | M | bramcohen/astra-w17-tail-mark 28d1f6740 Uniform2752InteriorHistoryTrace, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.12.1 | At previous zero both cell and tailCell store only marked contributions by late_test and the cell definitions | 6.2.2.7.12 | 3 | astra-w17 | low | S | bramcohen/astra-w17-tail-mark 28d1f6740 Uniform2752InteriorHistoryTrace, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.12.2 | At positive previous both late thresholds equal 33 and only unmarked contributions occur | 6.2.2.7.12 | 3 | astra-w17 | low | S | bramcohen/astra-w17-tail-mark 28d1f6740 Uniform2752InteriorHistoryTrace, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.12.3 | Read the bit of vertex 10 on both steps and keep the terminal bit false | 6.2.2.7.12 | 5 | astra-w17 | low | S | bramcohen/astra-w17-tail-mark 28d1f6740 Uniform2752InteriorHistoryTrace, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.12.4 | Transport fibres to the updated trace and keep both terminal support and exitMarks | 6.2.2.7.12 | 3 | astra-w17 | med | S | bramcohen/astra-w17-tail-mark 28d1f6740 Uniform2752InteriorHistoryTrace, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.12.5 | mark_early reads the destination for b<9 and trace_marks gives the required exit implications | 6.2.2.7.12 | 5 | astra-w17 | low | S | bramcohen/astra-w17-tail-mark 28d1f6740 Uniform2752InteriorHistoryTrace, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.12.6 | late_test with exits≤33 identifies the late comparison with previous zero | 6.2.2.7.12 | 5 | astra-w17 | low | S | bramcohen/astra-w17-tail-mark 28d1f6740 Uniform2752InteriorHistoryTrace, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.7.12.7 | mark_tail identifies the two tests at vertex 10, trace_tail and trace_tail_clear read the new bits | 6.2.2.7.12 | 5 | astra-w17 | low | S | bramcohen/astra-w17-tail-mark 28d1f6740 Uniform2752InteriorHistoryTrace, bramcohen/astra-w17-census 562a622af InteriorTailMark2752 |
| 6.2.2.8 | recur proves rounded value exists and covers ratValue | 6.2.2 | 3 | astra-w17 | med | M | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.2, bramcohen/w12-band-recheck c670cf485 BandProofRecheck2752 |
| 6.2.2.8.1 | Check all intermediate value options succeed for the selected cases | 6.2.2.8 | 3 | astra-w17 | med | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.2, bramcohen/w12-band-recheck c670cf485 BandProofRecheck2752 |
| 6.2.2.8.2 | Backward induction through plain, changed and mixed advances preserves upper rounding | 6.2.2.8 | 3 | astra-w17 | low | M | [InteriorJointClosure2752](InteriorJointClosure2752.md) §3.2, bramcohen/w12-band-recheck c670cf485 BandProofRecheck2752 |
| 6.2.2.9 | eval returns some (f k q c (previous k q c)) for the same case inputs | 6.2.2 | 3 | astra-w17 | med | M | [InteriorJointClosure2752](InteriorJointClosure2752.md) §4, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.9.1 | Compute previous from the selected order without dropping tied dates | 6.2.2.9 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §4, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.9.2 | Check roundedValue against the reference evaluator in every case | 6.2.2.9 | 3 | astra-w17 | med | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §4, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.9.3 | Use strict terminal growth at both guards, legacy Fold.terminal already fails q=4 width 16 | 6.2.2.9 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census 585245611 InteriorStrictGuard2752, [InteriorJointClosure2752](InteriorJointClosure2752.md) §4, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.9.4 | Generate caps in increasing order resetting the predecessor at each date | 6.2.2.9 | 3 | astra-w17 | med | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §4, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.2.9.5 | Check all 9704 case indices once and carry the predecessor across shard boundaries | 6.2.2.9 | 3 | astra-w17 | med | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §4, bramcohen/w2-band-inputs 415c12ba0 InteriorBandInputs2752 |
| 6.2.3 | price gives 257·exactSum f ≤ 572283269120 | 6.2 | 3 | astra-w17 | med | M | [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.1 | Sum cs75 to 2220768243 and multiply by 257 to check the budget | 6.2.3 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2 | Bound W·pairY / ((16·2^k)^q·2^200) by cs75 over 75 pairs | 6.2.3 | 3 | astra-w17 | med | M | [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.1 | q=4, width 16 check exactPair f 0 4 ≤ 2967 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.2 | q=4, width 32 check exactPair f 1 4 ≤ 125 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.3 | q=4, width 64 check exactPair f 2 4 ≤ 2 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.4 | q=5, width 16 check exactPair f 0 5 ≤ 51058 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.5 | q=5, width 32 check exactPair f 1 5 ≤ 2402 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.6 | q=5, width 64 check exactPair f 2 5 ≤ 22 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.7 | q=6, width 16 check exactPair f 0 6 ≤ 551535 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.8 | q=6, width 32 check exactPair f 1 6 ≤ 28989 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.9 | q=6, width 64 check exactPair f 2 6 ≤ 258 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.10 | q=7, width 16 check exactPair f 0 7 ≤ 3212286 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.11 | q=7, width 32 check exactPair f 1 7 ≤ 246342 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.12 | q=7, width 64 check exactPair f 2 7 ≤ 2170 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.13 | q=8, width 16 check exactPair f 0 8 ≤ 3897056 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.14 | q=8, width 32 check exactPair f 1 8 ≤ 1444635 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.15 | q=8, width 64 check exactPair f 2 8 ≤ 12729 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.16 | q=9, width 16 check exactPair f 0 9 ≤ 5064699 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.17 | q=9, width 32 check exactPair f 1 9 ≤ 3047211 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.18 | q=9, width 64 check exactPair f 2 9 ≤ 64359 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.19 | q=10, width 16 check exactPair f 0 10 ≤ 7022851 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.20 | q=10, width 32 check exactPair f 1 10 ≤ 2919533 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.21 | q=10, width 64 check exactPair f 2 10 ≤ 269060 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.22 | q=11, width 16 check exactPair f 0 11 ≤ 11768961 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.23 | q=11, width 32 check exactPair f 1 11 ≤ 2816488 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.24 | q=11, width 64 check exactPair f 2 11 ≤ 965926 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.25 | q=12, width 16 check exactPair f 0 12 ≤ 18612618 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.26 | q=12, width 32 check exactPair f 1 12 ≤ 5031196 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.27 | q=12, width 64 check exactPair f 2 12 ≤ 2612666 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.28 | q=13, width 16 check exactPair f 0 13 ≤ 28594227 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.29 | q=13, width 32 check exactPair f 1 13 ≤ 7917636 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.30 | q=13, width 64 check exactPair f 2 13 ≤ 3603951 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.31 | q=14, width 16 check exactPair f 0 14 ≤ 43254278 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.32 | q=14, width 32 check exactPair f 1 14 ≤ 10388030 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.33 | q=14, width 64 check exactPair f 2 14 ≤ 1872417 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.34 | q=15, width 16 check exactPair f 0 15 ≤ 60186537 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.35 | q=15, width 32 check exactPair f 1 15 ≤ 14482458 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.36 | q=15, width 64 check exactPair f 2 15 ≤ 798011 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.37 | q=16, width 16 check exactPair f 0 16 ≤ 84648084 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.38 | q=16, width 32 check exactPair f 1 16 ≤ 20427540 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.39 | q=16, width 64 check exactPair f 2 16 ≤ 521547 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.40 | q=17, width 16 check exactPair f 0 17 ≤ 105792250 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.41 | q=17, width 32 check exactPair f 1 17 ≤ 24797455 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.42 | q=17, width 64 check exactPair f 2 17 ≤ 790235 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.43 | q=18, width 16 check exactPair f 0 18 ≤ 125578544 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.44 | q=18, width 32 check exactPair f 1 18 ≤ 31502097 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.45 | q=18, width 64 check exactPair f 2 18 ≤ 826465 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.46 | q=19, width 16 check exactPair f 0 19 ≤ 145946976 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.47 | q=19, width 32 check exactPair f 1 19 ≤ 38805614 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.48 | q=19, width 64 check exactPair f 2 19 ≤ 1218044 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.49 | q=20, width 16 check exactPair f 0 20 ≤ 160592153 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.50 | q=20, width 32 check exactPair f 1 20 ≤ 45735612 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.51 | q=20, width 64 check exactPair f 2 20 ≤ 1532298 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.52 | q=21, width 16 check exactPair f 0 21 ≤ 169350537 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.53 | q=21, width 32 check exactPair f 1 21 ≤ 53248078 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.54 | q=21, width 64 check exactPair f 2 21 ≤ 1807124 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.55 | q=22, width 16 check exactPair f 0 22 ≤ 164986658 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.56 | q=22, width 32 check exactPair f 1 22 ≤ 57546385 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.57 | q=22, width 64 check exactPair f 2 22 ≤ 2052805 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.58 | q=23, width 16 check exactPair f 0 23 ≤ 119561937 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.59 | q=23, width 32 check exactPair f 1 23 ≤ 46661788 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.60 | q=23, width 64 check exactPair f 2 23 ≤ 1765689 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.61 | q=24, width 16 check exactPair f 0 24 ≤ 109612373 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.62 | q=24, width 32 check exactPair f 1 24 ≤ 47611078 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.63 | q=24, width 64 check exactPair f 2 24 ≤ 2010571 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.64 | q=25, width 16 check exactPair f 0 25 ≤ 87253211 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.65 | q=25, width 32 check exactPair f 1 25 ≤ 42314120 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.66 | q=25, width 64 check exactPair f 2 25 ≤ 1501595 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.67 | q=26, width 16 check exactPair f 0 26 ≤ 68062300 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.68 | q=26, width 32 check exactPair f 1 26 ≤ 36457016 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.69 | q=26, width 64 check exactPair f 2 26 ≤ 1276600 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.70 | q=27, width 16 check exactPair f 0 27 ≤ 59420111 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.71 | q=27, width 32 check exactPair f 1 27 ≤ 35299189 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.72 | q=27, width 64 check exactPair f 2 27 ≤ 1307753 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.73 | q=28, width 16 check exactPair f 0 28 ≤ 49507255 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.74 | q=28, width 32 check exactPair f 1 28 ≤ 31753215 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.3.2.75 | q=28, width 64 check exactPair f 2 28 ≤ 940252 | 6.2.3.2 | 3 | astra-w17 | med | S | bramcohen/astra-w17-census ee78985fa InteriorStrictPairs2752 (strict direct replay), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.4, [InteriorJointReview2752](InteriorJointReview2752.md) |
| 6.2.4 | Convert 4271/2 to the Bands premise by 2^20·4271/2=2239234048≤2530580843 | 6.2 | 3 | astra-w17 | low | S | [InteriorJointClosure2752](InteriorJointClosure2752.md) §1.2 |
| 6.3 | late via Uniform2752LatePort.lateSum2752 gives lateSum ≤ 1144 | 6 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1 | lateBatched2752 via weightedLate gives Edge.late·10^6 ≤ batchedTargets.late | 6.3 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1 | lateDirect2752 uses Six.weighted to give pooled direct ≤ 723609753 | 6.3.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1 | lo2752 rewrites early directTicks then invokes lowTicks2752 at q=3 through 6 | 6.3.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.1 | q=3, width 16 via totalTrace3U16 gives pooled charge ≤ 78 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.2 | q=3, width 32 via totalTrace3U32 gives pooled charge ≤ 6 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.3 | q=3, width 64 via totalTrace3U64 gives pooled charge ≤ 1 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.4 | q=4, width 16 via totalRoll4U16 gives pooled charge ≤ 745299 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.5 | q=4, width 32 via totalSimple4U32 gives pooled charge ≤ 39544 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.6 | q=4, width 64 via totalSimple4U64 gives pooled charge ≤ 320 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.7 | q=5, width 16 via totalMiddle5U16 gives pooled charge ≤ 3870819 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.8 | q=5, width 32 via totalLeanOnly5U32 gives pooled charge ≤ 596996 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.9 | q=5, width 64 via totalLeanOnly5U64 gives pooled charge ≤ 8515 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.10 | q=6, width 16 via totalRollSix gives pooled charge ≤ 8189112 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.11 | q=6, width 32 via totalLeanOnly6U32 gives pooled charge ≤ 2774833 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.1.12 | q=6, width 64 via totalLeanOnly6U64 gives pooled charge ≤ 109062 | 6.3.1.1.1 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.1.1.2 | LateDirectChecked.verified via from_loads bounds acrossDates by directFee for q≥7 | 6.3.1.1 | 6 | astra-w17 | low | S | [LateDirectChecked](../../src/LateDirectChecked.lean) |
| 6.3.1.1.2.1 | tables_ok verifies the shared direct bank | 6.3.1.1.2 | 6 | astra-w17 | low | S | [LateDirectBankVerified](../../src/LateDirectBankVerified.lean) |
| 6.3.1.1.2.2 | loads supplies all direct Load certificates by width and load | 6.3.1.1.2 | 6 | astra-w17 | low | S | [LateDirectChecked](../../src/LateDirectChecked.lean) |
| 6.3.1.1.2.2.1 | N7.load16 verifies direct Load at q=7, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady7](../../src/LateDirectReady7.lean) |
| 6.3.1.1.2.2.2 | N7.load32 verifies direct Load at q=7, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady7](../../src/LateDirectReady7.lean) |
| 6.3.1.1.2.2.3 | N7.load64 verifies direct Load at q=7, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady7](../../src/LateDirectReady7.lean) |
| 6.3.1.1.2.2.4 | N8.load16 verifies direct Load at q=8, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady8](../../src/LateDirectReady8.lean) |
| 6.3.1.1.2.2.5 | N8.load32 verifies direct Load at q=8, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady8](../../src/LateDirectReady8.lean) |
| 6.3.1.1.2.2.6 | N8.load64 verifies direct Load at q=8, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady8](../../src/LateDirectReady8.lean) |
| 6.3.1.1.2.2.7 | N9.load16 verifies direct Load at q=9, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady9](../../src/LateDirectReady9.lean) |
| 6.3.1.1.2.2.8 | N9.load32 verifies direct Load at q=9, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady9](../../src/LateDirectReady9.lean) |
| 6.3.1.1.2.2.9 | N9.load64 verifies direct Load at q=9, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady9](../../src/LateDirectReady9.lean) |
| 6.3.1.1.2.2.10 | N10.load16 verifies direct Load at q=10, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady10](../../src/LateDirectReady10.lean) |
| 6.3.1.1.2.2.11 | N10.load32 verifies direct Load at q=10, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady10](../../src/LateDirectReady10.lean) |
| 6.3.1.1.2.2.12 | N10.load64 verifies direct Load at q=10, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady10](../../src/LateDirectReady10.lean) |
| 6.3.1.1.2.2.13 | N11.load16 verifies direct Load at q=11, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady11](../../src/LateDirectReady11.lean) |
| 6.3.1.1.2.2.14 | N11.load32 verifies direct Load at q=11, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady11](../../src/LateDirectReady11.lean) |
| 6.3.1.1.2.2.15 | N11.load64 verifies direct Load at q=11, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady11](../../src/LateDirectReady11.lean) |
| 6.3.1.1.2.2.16 | N12.load16 verifies direct Load at q=12, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady12](../../src/LateDirectReady12.lean) |
| 6.3.1.1.2.2.17 | N12.load32 verifies direct Load at q=12, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady12](../../src/LateDirectReady12.lean) |
| 6.3.1.1.2.2.18 | N12.load64 verifies direct Load at q=12, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady12](../../src/LateDirectReady12.lean) |
| 6.3.1.1.2.2.19 | N13.load16 verifies direct Load at q=13, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady13](../../src/LateDirectReady13.lean) |
| 6.3.1.1.2.2.20 | N13.load32 verifies direct Load at q=13, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady13](../../src/LateDirectReady13.lean) |
| 6.3.1.1.2.2.21 | N13.load64 verifies direct Load at q=13, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady13](../../src/LateDirectReady13.lean) |
| 6.3.1.1.2.2.22 | N14.load16 verifies direct Load at q=14, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady14](../../src/LateDirectReady14.lean) |
| 6.3.1.1.2.2.23 | N14.load32 verifies direct Load at q=14, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady14](../../src/LateDirectReady14.lean) |
| 6.3.1.1.2.2.24 | N14.load64 verifies direct Load at q=14, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady14](../../src/LateDirectReady14.lean) |
| 6.3.1.1.2.2.25 | N15.load16 verifies direct Load at q=15, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady15](../../src/LateDirectReady15.lean) |
| 6.3.1.1.2.2.26 | N15.load32 verifies direct Load at q=15, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady15](../../src/LateDirectReady15.lean) |
| 6.3.1.1.2.2.27 | N15.load64 verifies direct Load at q=15, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady15](../../src/LateDirectReady15.lean) |
| 6.3.1.1.2.2.28 | N16.load16 verifies direct Load at q=16, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady16](../../src/LateDirectReady16.lean) |
| 6.3.1.1.2.2.29 | N16.load32 verifies direct Load at q=16, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady16](../../src/LateDirectReady16.lean) |
| 6.3.1.1.2.2.30 | N16.load64 verifies direct Load at q=16, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady16](../../src/LateDirectReady16.lean) |
| 6.3.1.1.2.2.31 | N17.load16 verifies direct Load at q=17, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady17](../../src/LateDirectReady17.lean) |
| 6.3.1.1.2.2.32 | N17.load32 verifies direct Load at q=17, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady17](../../src/LateDirectReady17.lean) |
| 6.3.1.1.2.2.33 | N17.load64 verifies direct Load at q=17, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady17](../../src/LateDirectReady17.lean) |
| 6.3.1.1.2.2.34 | N18.load16 verifies direct Load at q=18, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady18](../../src/LateDirectReady18.lean) |
| 6.3.1.1.2.2.35 | N18.load32 verifies direct Load at q=18, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady18](../../src/LateDirectReady18.lean) |
| 6.3.1.1.2.2.36 | N18.load64 verifies direct Load at q=18, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady18](../../src/LateDirectReady18.lean) |
| 6.3.1.1.2.2.37 | N19.load16 verifies direct Load at q=19, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady19](../../src/LateDirectReady19.lean) |
| 6.3.1.1.2.2.38 | N19.load32 verifies direct Load at q=19, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady19](../../src/LateDirectReady19.lean) |
| 6.3.1.1.2.2.39 | N19.load64 verifies direct Load at q=19, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady19](../../src/LateDirectReady19.lean) |
| 6.3.1.1.2.2.40 | N20.load16 verifies direct Load at q=20, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady20](../../src/LateDirectReady20.lean) |
| 6.3.1.1.2.2.41 | N20.load32 verifies direct Load at q=20, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady20](../../src/LateDirectReady20.lean) |
| 6.3.1.1.2.2.42 | N20.load64 verifies direct Load at q=20, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady20](../../src/LateDirectReady20.lean) |
| 6.3.1.1.2.2.43 | N21.load16 verifies direct Load at q=21, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady21](../../src/LateDirectReady21.lean) |
| 6.3.1.1.2.2.44 | N21.load32 verifies direct Load at q=21, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady21](../../src/LateDirectReady21.lean) |
| 6.3.1.1.2.2.45 | N21.load64 verifies direct Load at q=21, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady21](../../src/LateDirectReady21.lean) |
| 6.3.1.1.2.2.46 | N22.load16 verifies direct Load at q=22, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady22](../../src/LateDirectReady22.lean) |
| 6.3.1.1.2.2.47 | N22.load32 verifies direct Load at q=22, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady22](../../src/LateDirectReady22.lean) |
| 6.3.1.1.2.2.48 | N22.load64 verifies direct Load at q=22, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady22](../../src/LateDirectReady22.lean) |
| 6.3.1.1.2.2.49 | N23.load16 verifies direct Load at q=23, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady23](../../src/LateDirectReady23.lean) |
| 6.3.1.1.2.2.50 | N23.load32 verifies direct Load at q=23, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady23](../../src/LateDirectReady23.lean) |
| 6.3.1.1.2.2.51 | N23.load64 verifies direct Load at q=23, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady23](../../src/LateDirectReady23.lean) |
| 6.3.1.1.2.2.52 | N24.load16 verifies direct Load at q=24, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady24](../../src/LateDirectReady24.lean) |
| 6.3.1.1.2.2.53 | N24.load32 verifies direct Load at q=24, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady24](../../src/LateDirectReady24.lean) |
| 6.3.1.1.2.2.54 | N24.load64 verifies direct Load at q=24, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady24](../../src/LateDirectReady24.lean) |
| 6.3.1.1.2.2.55 | N25.load16 verifies direct Load at q=25, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady25](../../src/LateDirectReady25.lean) |
| 6.3.1.1.2.2.56 | N25.load32 verifies direct Load at q=25, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady25](../../src/LateDirectReady25.lean) |
| 6.3.1.1.2.2.57 | N25.load64 verifies direct Load at q=25, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady25](../../src/LateDirectReady25.lean) |
| 6.3.1.1.2.2.58 | N26.load16 verifies direct Load at q=26, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady26](../../src/LateDirectReady26.lean) |
| 6.3.1.1.2.2.59 | N26.load32 verifies direct Load at q=26, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady26](../../src/LateDirectReady26.lean) |
| 6.3.1.1.2.2.60 | N26.load64 verifies direct Load at q=26, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady26](../../src/LateDirectReady26.lean) |
| 6.3.1.1.2.2.61 | N27.load16 verifies direct Load at q=27, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady27](../../src/LateDirectReady27.lean) |
| 6.3.1.1.2.2.62 | N27.load32 verifies direct Load at q=27, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady27](../../src/LateDirectReady27.lean) |
| 6.3.1.1.2.2.63 | N27.load64 verifies direct Load at q=27, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady27](../../src/LateDirectReady27.lean) |
| 6.3.1.1.2.2.64 | N28.load16 verifies direct Load at q=28, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady28](../../src/LateDirectReady28.lean) |
| 6.3.1.1.2.2.65 | N28.load32 verifies direct Load at q=28, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady28](../../src/LateDirectReady28.lean) |
| 6.3.1.1.2.2.66 | N28.load64 verifies direct Load at q=28, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S | [LateDirectReady28](../../src/LateDirectReady28.lean) |
| 6.3.1.2 | weightedIncompleteClosed gives pooled incomplete ≤ 384789314 | 6.3.1 | 6 | astra-w17 | low | S | [Uniform2754ChainLateProofDpIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean) |
| 6.3.1.2.1 | weightedIncomplete_of_series reduces the last rows by terminal_all and series_start | 6.3.1.2 | 6 | astra-w17 | low | S | [Uniform2754LateIncompleteSeries](../../src/Uniform2754LateIncompleteSeries.lean) |
| 6.3.1.2.2 | SeriesChecks.ofRows supplies series at every width, q=7 through 28 and c<2 | 6.3.1.2 | 6 | astra-w17 | low | S | [Uniform2754ChainLateProofDpIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean) |
| 6.3.1.2.2.1 | Fast.words_of_matrices uses lateMatrices | 6.3.1.2.2 | 6 | astra-w17 | low | S | [Uniform2754ChainLateProofDpIncompleteClosed](../../src/Uniform2754ChainLateProofDpIncompleteClosed.lean) |
| 6.3.1.2.2.2 | Fast.allRows dispatches the installed RowChecks | 6.3.1.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.1 | rowsN7U16C0 gives RowChecks words 7 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.2 | rowsN7U16C1 gives RowChecks words 7 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.3 | rowsN7U32C0 gives RowChecks words 7 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.4 | rowsN7U32C1 gives RowChecks words 7 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.5 | rowsN7U64C0 gives RowChecks words 7 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.6 | rowsN7U64C1 gives RowChecks words 7 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.7 | rowsN8U16C0 gives RowChecks words 8 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.8 | rowsN8U16C1 gives RowChecks words 8 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.9 | rowsN8U32C0 gives RowChecks words 8 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.10 | rowsN8U32C1 gives RowChecks words 8 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.11 | rowsN8U64C0 gives RowChecks words 8 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.12 | rowsN8U64C1 gives RowChecks words 8 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.13 | rowsN9U16C0 gives RowChecks words 9 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.14 | rowsN9U16C1 gives RowChecks words 9 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.15 | rowsN9U32C0 gives RowChecks words 9 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.16 | rowsN9U32C1 gives RowChecks words 9 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.17 | rowsN9U64C0 gives RowChecks words 9 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.18 | rowsN9U64C1 gives RowChecks words 9 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.19 | rowsN10U16C0 gives RowChecks words 10 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.20 | rowsN10U16C1 gives RowChecks words 10 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.21 | rowsN10U32C0 gives RowChecks words 10 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.22 | rowsN10U32C1 gives RowChecks words 10 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.23 | rowsN10U64C0 gives RowChecks words 10 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.24 | rowsN10U64C1 gives RowChecks words 10 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.25 | rowsN11U16C0 gives RowChecks words 11 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.26 | rowsN11U16C1 gives RowChecks words 11 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.27 | rowsN11U32C0 gives RowChecks words 11 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.28 | rowsN11U32C1 gives RowChecks words 11 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.29 | rowsN11U64C0 gives RowChecks words 11 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.30 | rowsN11U64C1 gives RowChecks words 11 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.31 | rowsN12U16C0 gives RowChecks words 12 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.32 | rowsN12U16C1 gives RowChecks words 12 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.33 | rowsN12U32C0 gives RowChecks words 12 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.34 | rowsN12U32C1 gives RowChecks words 12 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.35 | rowsN12U64C0 gives RowChecks words 12 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.36 | rowsN12U64C1 gives RowChecks words 12 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.37 | rowsN13U16C0 gives RowChecks words 13 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.38 | rowsN13U16C1 gives RowChecks words 13 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.39 | rowsN13U32C0 gives RowChecks words 13 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.40 | rowsN13U32C1 gives RowChecks words 13 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.41 | rowsN13U64C0 gives RowChecks words 13 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.42 | rowsN13U64C1 gives RowChecks words 13 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.43 | rowsN14U16C0 gives RowChecks words 14 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.44 | rowsN14U16C1 gives RowChecks words 14 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.45 | rowsN14U32C0 gives RowChecks words 14 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.46 | rowsN14U32C1 gives RowChecks words 14 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.47 | rowsN14U64C0 gives RowChecks words 14 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.48 | rowsN14U64C1 gives RowChecks words 14 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.49 | rowsN15U16C0 gives RowChecks words 15 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.50 | rowsN15U16C1 gives RowChecks words 15 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.51 | rowsN15U32C0 gives RowChecks words 15 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.52 | rowsN15U32C1 gives RowChecks words 15 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.53 | rowsN15U64C0 gives RowChecks words 15 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.54 | rowsN15U64C1 gives RowChecks words 15 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.55 | rowsN16U16C0 gives RowChecks words 16 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.56 | rowsN16U16C1 gives RowChecks words 16 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.57 | rowsN16U32C0 gives RowChecks words 16 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.58 | rowsN16U32C1 gives RowChecks words 16 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.59 | rowsN16U64C0 gives RowChecks words 16 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.60 | rowsN16U64C1 gives RowChecks words 16 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.61 | rowsN17U16C0 gives RowChecks words 17 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.62 | rowsN17U16C1 gives RowChecks words 17 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.63 | rowsN17U32C0 gives RowChecks words 17 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.64 | rowsN17U32C1 gives RowChecks words 17 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.65 | rowsN17U64C0 gives RowChecks words 17 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.66 | rowsN17U64C1 gives RowChecks words 17 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.67 | rowsN18U16C0 gives RowChecks words 18 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.68 | rowsN18U16C1 gives RowChecks words 18 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.69 | rowsN18U32C0 gives RowChecks words 18 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.70 | rowsN18U32C1 gives RowChecks words 18 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.71 | rowsN18U64C0 gives RowChecks words 18 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.72 | rowsN18U64C1 gives RowChecks words 18 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.73 | rowsN19U16C0 gives RowChecks words 19 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.74 | rowsN19U16C1 gives RowChecks words 19 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.75 | rowsN19U32C0 gives RowChecks words 19 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.76 | rowsN19U32C1 gives RowChecks words 19 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.77 | rowsN19U64C0 gives RowChecks words 19 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.78 | rowsN19U64C1 gives RowChecks words 19 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.79 | rowsN20U16C0 gives RowChecks words 20 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.80 | rowsN20U16C1 gives RowChecks words 20 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.81 | rowsN20U32C0 gives RowChecks words 20 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.82 | rowsN20U32C1 gives RowChecks words 20 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.83 | rowsN20U64C0 gives RowChecks words 20 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.84 | rowsN20U64C1 gives RowChecks words 20 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.85 | rowsN21U16C0 gives RowChecks words 21 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.86 | rowsN21U16C1 gives RowChecks words 21 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.87 | rowsN21U32C0 gives RowChecks words 21 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.88 | rowsN21U32C1 gives RowChecks words 21 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.89 | rowsN21U64C0 gives RowChecks words 21 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.90 | rowsN21U64C1 gives RowChecks words 21 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.91 | rowsN22U16C0 gives RowChecks words 22 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.92 | rowsN22U16C1 gives RowChecks words 22 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.93 | rowsN22U32C0 gives RowChecks words 22 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.94 | rowsN22U32C1 gives RowChecks words 22 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.95 | rowsN22U64C0 gives RowChecks words 22 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.96 | rowsN22U64C1 gives RowChecks words 22 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.97 | rowsN23U16C0 gives RowChecks words 23 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.98 | rowsN23U16C1 gives RowChecks words 23 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.99 | rowsN23U32C0 gives RowChecks words 23 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.100 | rowsN23U32C1 gives RowChecks words 23 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.101 | rowsN23U64C0 gives RowChecks words 23 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.102 | rowsN23U64C1 gives RowChecks words 23 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.103 | rowsN24U16C0 gives RowChecks words 24 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.104 | rowsN24U16C1 gives RowChecks words 24 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.105 | rowsN24U32C0 gives RowChecks words 24 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.106 | rowsN24U32C1 gives RowChecks words 24 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.107 | rowsN24U64C0 gives RowChecks words 24 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.108 | rowsN24U64C1 gives RowChecks words 24 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.109 | rowsN25U16C0 gives RowChecks words 25 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.110 | rowsN25U16C1 gives RowChecks words 25 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.111 | rowsN25U32C0 gives RowChecks words 25 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.112 | rowsN25U32C1 gives RowChecks words 25 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.113 | rowsN25U64C0 gives RowChecks words 25 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.114 | rowsN25U64C1 gives RowChecks words 25 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.115 | rowsN26U16C0 gives RowChecks words 26 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.116 | rowsN26U16C1 gives RowChecks words 26 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.117 | rowsN26U32C0 gives RowChecks words 26 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.118 | rowsN26U32C1 gives RowChecks words 26 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.119 | rowsN26U64C0 gives RowChecks words 26 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.120 | rowsN26U64C1 gives RowChecks words 26 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.121 | rowsN27U16C0 gives RowChecks words 27 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.122 | rowsN27U16C1 gives RowChecks words 27 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.123 | rowsN27U32C0 gives RowChecks words 27 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.124 | rowsN27U32C1 gives RowChecks words 27 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.125 | rowsN27U64C0 gives RowChecks words 27 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.126 | rowsN27U64C1 gives RowChecks words 27 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.127 | rowsN28U16C0 gives RowChecks words 28 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.128 | rowsN28U16C1 gives RowChecks words 28 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.129 | rowsN28U32C0 gives RowChecks words 28 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.130 | rowsN28U32C1 gives RowChecks words 28 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.131 | rowsN28U64C0 gives RowChecks words 28 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.1.2.2.2.132 | rowsN28U64C1 gives RowChecks words 28 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S | [Uniform2754LateProductRows](../../src/Uniform2754LateProductRows.lean) |
| 6.3.2 | batched_late_le_cap checks 1199570944/2^20 ≤ 1144 | 6.3 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.3.3 | lateSum and Edge.late·10^6 coincide by definition on the Bands input | 6.3 | 6 | astra-w17 | low | S | [Uniform2752LatePort](../../src/Uniform2752LatePort.lean) |
| 6.4 | LowBalance2752.images2752_low_bill_of_bands applies hM1_of_balance | 6 | 6 | astra-w17 | low | S | [LowBalance2752](../../src/LowBalance2752.lean) |
| 6.4.1 | Ledger scale 5713/4002 by reflexivity | 6.4 | 6 | astra-w17 | low | S | [LowBalance2752](../../src/LowBalance2752.lean) |
| 6.4.2 | Tick denominator 2^20 is positive | 6.4 | 6 | astra-w17 | low | S | [LowBalance2752](../../src/LowBalance2752.lean) |
| 6.4.3 | Check 1136 + 2530580843/2^20 + 1144 ≤ 4711.5 | 6.4 | 6 | astra-w17 | low | S | [LowBalance2752](../../src/LowBalance2752.lean) |
| 6.8 | Section 6 contribution to source, time and memory gates | 6 | 2 | astra-w17 | high | M | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [LateDirectPlan](LateDirectPlan.md), [InteriorLoadCost2752](InteriorLoadCost2752.md) (partial) |
| 6.8.1 | Closure contribution fits the 32 MiB root limit | 6.8 | 2 | astra-w17 | high | M | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [LateDirectPlan](LateDirectPlan.md), [InteriorLoadCost2752](InteriorLoadCost2752.md) (partial) |
| 6.8.1.1 | Measure retained and source closure against the 1024 KiB allocation after import pruning | 6.8.1 | 2 | astra-w17 | high | M | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [RetainCost2752](RetainCost2752.md), bramcohen/astra-w17-source-proof 16e20263b SourceRankEnvelope2752 (partial) |
| 6.8.1.2 | Measure interior source and tables after deduplicating shared dependencies | 6.8.1 | 2 | astra-w17 | high | M | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.3 (partial) |
| 6.8.1.3 | Isolate incremental late and fold source after shared modules | 6.8.1 | 2 | astra-w17 | med | S | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [LateDirectRateCache](LateDirectRateCache.md), [checklist](../CHECKLIST.md) (partial) |
| 6.8.2 | Total kernel contribution fits the 10 h root limit | 6.8 | 2 | astra-w17 | high | L | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [LateDirectPlan](LateDirectPlan.md), [InteriorLoadCost2752](InteriorLoadCost2752.md) (partial) |
| 6.8.2.1 | Fit retained and source checks into 1400 seconds including export and replay, measure all 95 cells | 6.8.2 | 2 | astra-w17 | high | L | bramcohen/astra-w17-census 7c638dd44 DirectFoldCost2752, affd33774 DirectTicketMixture2752, f24804730 WalkHotProducts2752 (partial), bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), bramcohen/astra-w17-source-proof 16e20263b SourceOldAge2752 and SourceRankEnvelope2752 (partial) |
| 6.8.2.2 | Measure all interior load and matrix shards including shared checks | 6.8.2 | 2 | astra-w17 | high | L | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [InteriorLoadCost2752](InteriorLoadCost2752.md), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.3 (partial) |
| 6.8.2.3 | Measure incremental late and fold time | 6.8.2 | 2 | astra-w17 | med | S | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [LateDirectRateCache](LateDirectRateCache.md) (partial) |
| 6.8.3 | Every module stays within 24 GiB | 6.8 | 2 | astra-w17 | med | M | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [LateDirectPlan](LateDirectPlan.md), [InteriorLoadCost2752](InteriorLoadCost2752.md) (partial) |
| 6.8.3.1 | Measure retained shard memory for all loads against the 10 GiB process allocation | 6.8.3 | 2 | astra-w17 | med | S | bramcohen/astra-w17-census 7c638dd44 DirectFoldCost2752 (probe only), bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), bramcohen/astra-w23-source 275c88ebb SourceLean2752 isolated probes (partial) |
| 6.8.3.2 | Bound interior shard memory by measuring the first hundred cases of (0,21) and remaining shards | 6.8.3 | 2 | astra-w17 | med | S | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [InteriorJointClosure2752](InteriorJointClosure2752.md) §4.3, [InteriorLoadCost2752](InteriorLoadCost2752.md) (partial) |
| 6.8.3.3 | Verify late and fold module peaks on the final closure | 6.8.3 | 2 | astra-w17 | low | S | bramcohen/astra-w17-census 0c7ff8993 LowBillDimensions2752 (scenario only), [LateDirectRateCache](LateDirectRateCache.md) (partial) |

## 7. Image and signer

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 7 | Assemble the reader and companion certificate from the installed signer fields | 1.5 | 3 | w2 | med | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.1 | Switch images2752 to SignerLog.sub and transport only the unchanged interfaces | 7 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogImage2752.lean |
| 7.1.1 | Images2752 selects the log signer and LegacyImages2752 preserves the earlier triple | 7.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Images2752.lean |
| 7.1.1.1 | Compute equality of keygen and verifier images by unfolding both triples | 7.1.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Images2752.lean |
| 7.1.1.2 | Compute the selected signing image from SignLogImage2752 and SignLogCode2752 | 7.1.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogImage2752.lean |
| 7.1.2 | SignerLog.sub_signature and sub_bytes fix the signature and executable sizes | 7.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.2.1 | Compute 2856 + 72984 + 114992 = 190832 bytes and signature length 2752 | 7.1.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.3 | sub_admission combines the three bounds through admission_iff | 7.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.3.1 | Check Keygen.Image2752.valid.1 on the installed keygen bytes | 7.1.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.3.2 | Check SignerLog.size_lt_limit on the installed signer bytes | 7.1.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.3.3 | Check Verifier.valid.1 on the installed verifier bytes | 7.1.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.4 | keygen_run and verify_run preserve the initial states and execution for each input | 7.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.4.1 | Reduce the input layouts and loaded buffers at the two unchanged modes | 7.1.4 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.5 | keyEvidence transports plan, budget, table and cost to sub | 7.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.5.1 | key_local reuses the same final state via key_final and the unchanged keygen run | 7.1.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.5.2 | Rewrite the keygen moment by keygenMoment_eq_direct for each fixed secret | 7.1.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.6 | verify_cycles, verify_compressions and verify_path preserve all verifier inputs | 7.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.6.1 | Reduce the verification path and limits definitionally after the switch | 7.1.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.1.7 | Separate earlier live witnesses by image before transferring any target reader use | 7.1 | 3 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogSwitch2752.md |
| 7.1.7.1 | Keep the leaf split and retained launch witnesses tied to legacy2752 | 7.1.7 | 3 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogSwitch2752.md |
| 7.1.7.2 | Check both sign inputs in any two-message reader application use the installed triple | 7.1.7 | 3 | w2 | med | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.2 | installedCompleteOfPhysicalOwners supplies images2752.Completeness | 7 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerComplete2752.lean |
| 7.2.1 | installedCompleteOfOwnerRows instantiates owner with InstalledRows.physicalOwners from 7.5 | 7.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Owner2752.lean |
| 7.2.1.1 | Derive the found tree witness for every successful root using topAgreement.returned from 7.4 | 7.2.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Owner2752.lean |
| 7.2.1.2 | Specialize rows_of_returned to found and owner to get all HasCappedRows from 7.5 | 7.2.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperAssembly2752.lean |
| 7.2.2 | installedCompleteOfCappedRows supplies the CapIssue.Statement of 7.3 to completeOfCappedRows | 7.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Complete2752.lean |
| 7.2.2.1 | Set fuel to 2^25 and slots to 15 in images2752_complete_log | 7.2.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Complete2752.lean |
| 7.2.2.2 | Instantiate tail with cap_tail_le using 7.4 and 7.5 | 7.2.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Complete2752.lean |
| 7.2.3 | Discharge fits for the common budget budgetOf (tie 0) by tie_fits 0 | 7.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752KeygenTieFull.lean |
| 7.2.3.1 | Evaluate the common keygen cycle bound below CYCLE_LIMIT | 7.2.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752KeygenTieFull.lean |
| 7.2.4 | Discharge path for every sk using KeygenTie.path_of_tie_at | 7.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752KeygenTieFull.lean |
| 7.2.4.1 | Supply T sk by KeygenTie.tie sk | 7.2.4 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752KeygenTieFull.lean |
| 7.2.4.2 | Reduce hb to equality of budgetOf (tie sk) and budgetOf (tie 0) | 7.2.4 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752KeygenTieFull.lean |
| 7.2.4.3 | Supply hm by tie_hm sk for the four ordinary instruction counts | 7.2.4 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752KeygenTieFull.lean |
| 7.2.5 | Bound the key event KeygenTie.plan.lost by 2047 / 2^139 via lost_bound and key_direct | 7.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752LostBound.lean |
| 7.2.5.1 | Choose D by D_lost KeygenTie.plan | 7.2.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752LostBound.lean |
| 7.2.5.2 | Prove covers by covers_lost for the lifted lost event | 7.2.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752LostBound.lean |
| 7.2.5.3 | Supply x by draws_lost on the same table | 7.2.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752LostBound.lean |
| 7.2.5.4 | Prove onMiss by onMiss_lost at each sk using narrow and model sk | 7.2.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752LostBound.lean |
| 7.2.5.4.1 | Use KeygenTie.narrow to identify the successful root representation | 7.2.5.4 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Complete2752.lean |
| 7.2.5.4.2 | Use KeygenTie.model sk for EmptyRoot on the missing tree | 7.2.5.4 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Complete2752.lean |
| 7.2.6 | images2752_complete combines key loss and the per-message joint tail | 7.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SecurityClose2752.lean |
| 7.2.6.1 | Union over 2^256 messages at fixed secret and shared oracle without message independence | 7.2.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Uniform2754CompletenessLostKeyRun.lean |
| 7.2.6.2 | Compute Submission.frames_only_budget as 2047 / 2^139 + 2^256 / 2^395 = 1 / 2^128 | 7.2.6 | 6 | w2 | low | S | main 9b5586cc3 HonestPointwise.lean (WrittenCoverage A-budget) |
| 7.2.6.3 | Keygen.total_and_terminates supplies total from the common path and fits | 7.2.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SecurityClose2752.lean |
| 7.2.6.4 | Verifier.LayerBudget.limits_proved gives the verifier cycle limit for this triple | 7.2.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SecurityClose2752.lean |
| 7.2.6.5 | Compute 502029 < CYCLE_LIMIT for the verifier room premise | 7.2.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SecurityClose2752.lean |
| 7.2.6.6 | Issued.verify_sign composes wire, query, accepts, issue and verify with cycles and room | 7.2.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SecurityClose2752.lean |
| 7.3 | CapIssue.installedStatement proves issue for every h, sk, m, pk with successful keygen | 7 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Installed2752.lean |
| 7.3.1 | Establish Signer.IssueWire.wire for the original packed SplitSalt body on main | 7.3 | 6 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean (WrittenCoverage S8–10) |
| 7.3.1.1 | Check layout parameters 0, 64, 64, 28 and stamp_same by reduction | 7.3.1 | 5 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean |
| 7.3.2 | Set query to Issued.SplitSalt.ask m on the parsed salt | 7.3 | 6 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean (WrittenCoverage S8–10) |
| 7.3.2.1 | Compute the salt projection using SplitSalt.read_parsed | 7.3.2 | 5 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean |
| 7.3.3 | Set accepts to the verifier paths before and after writing the digest | 7.3 | 6 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean (WrittenCoverage S8–10) |
| 7.3.3.1 | Require QueryAt for the message and salt from the packed signature | 7.3.3 | 5 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean |
| 7.3.3.2 | Require Halt after writeHash on the same verifier state | 7.3.3 | 5 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean |
| 7.3.4 | Transfer main IssueWire.verify via verify_issued to the switched verifier | 7.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignIssueWire2752.lean |
| 7.3.4.1 | Derive wire.pack b = buf from parsed by raw_exact | 7.3.4 | 6 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean |
| 7.3.4.2 | Rewrite ok using packed bytes and the recovered salt to prove Issued.Verify | 7.3.4 | 6 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean |
| 7.3.4.3 | IssueWire.verify proves Issued.Verify for every oracle, message and public key on main | 7.3.4 | 6 | w2 | low | S | main 9b5586cc3 SignIssueWire2752.lean (WrittenCoverage S12) |
| 7.3.5 | statementOfReturned splits the top-root result under the key output hypothesis | 7.3 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Outer2752.lean |
| 7.3.5.1 | On none, outerMiss gives a boot path with impossible successful continuation | 7.3.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Outer2752.lean |
| 7.3.5.2 | On some p, recover Returned from topAgreement at that pair | 7.3.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Outer2752.lean |
| 7.3.5.3 | pair_key uses run, tie_fits sk, key and pair to identify pk with packetKey h p | 7.3.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogS11Outer2752.lean |
| 7.3.5.4 | Discharge found with signingOfReturned ret pair | 7.3.5 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogRetainedIssue2752.lean |
| 7.3.5.4.1 | Carry the returned tree and mark into readyKept at the first scan | 7.3.5.4 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogRetainedIssue2752.lean |
| 7.3.5.4.2 | Use loopKept to retain the issuance invariant across skipped and paid scans | 7.3.5.4 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogRetainedIssue2752.lean |
| 7.3.5.4.3 | Prove both verifier paths of 7.3.3 for each successful packed output | 7.3.5.4 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogRetainedIssue2752.lean |
| 7.4 | Bound simultaneous key survival and no signature output for each fixed sk and m | 7 | 5 | w2 | med | L | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.1 | installedActualCover obtains CapActualCover by actualCoverOfAgreement | 7.4 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Actual2752.lean |
| 7.4.1.1 | Prove topAgreement for each h and successful pair p | 7.4.1 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Actual2752.lean |
| 7.4.1.1.1 | Read sk and m from offsets 0 and 48 by loaded and size_lt_limit | 7.4.1.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Actual2752.lean |
| 7.4.1.1.2 | beforeTip carries the key from treeState through the leaf and initial seek | 7.4.1.1 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Actual2752.lean |
| 7.4.1.1.3 | sign_full simulates the seek through the top return | 7.4.1.1 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5SignFull2752.lean |
| 7.4.1.1.4 | Project the postcondition at the top return PC | 7.4.1.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Actual2752.lean |
| 7.4.1.1.5 | Restrict calls to the scan footprint by scan_queries, scan_common and footprint_of_qall | 7.4.1.1 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Actual2752.lean |
| 7.4.1.1.6 | Use root_narrow and the successful postcondition to recover hit and read | 7.4.1.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Actual2752.lean |
| 7.4.1.2 | Recover Returned from the first top call on the same oracle | 7.4.1 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5FirstReturn2752.lean |
| 7.4.2 | installedStages instantiates CapStageModel.ofLocations at every sk and m | 7.4 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.1 | Supply tailLoaded at the initial signing state | 7.4.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.2 | Prove the stage3 relation for the installed target | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.3 | Prove the stage2 execution relation | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.4 | Prove the stage1 execution relation | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.5 | Prove the stage0 execution relation | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.6 | Supply compose for the four stage results | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.7 | Supply ok3 after the third-stage success | 7.4.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.8 | Supply ok2 after the second-stage success | 7.4.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.9 | Supply ok1 after the first-stage success | 7.4.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.10 | Prove carry3 into stage 2 | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.11 | Prove carry2 into stage 1 | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Tail2752.lean |
| 7.4.2.12 | For every D with cover, project logLocations.third | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogStageLocations2752.lean |
| 7.4.2.13 | Project logLocations.second at the same table | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogStageLocations2752.lean |
| 7.4.2.14 | Project logLocations.first at the same table | 7.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogStageLocations2752.lean |
| 7.4.3 | cap_tail_fixed_lt combines st, rows μ and work for the joint law | 7.4 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.1 | cap_active_rate prices active failures from the row argument in 7.5 | 7.4.3 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.1.1 | Derive replay for every covered D from the stage locations | 7.4.3.1 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.1.2 | Supply regionsApart D for the row regions | 7.4.3.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.1.3 | Supply common_disjoint for the signing initial state | 7.4.3.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.1.4 | Supply noSeedR for the same state | 7.4.3.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.1.5 | Supply fp.first by active pricing in 7.5.6 | 7.4.3.1 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.2 | cap_conditioned turns marked survival and missing output into stopped = 1 | 7.4.3 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.2.1 | Recover p, the root equation and mark from marked_pair | 7.4.3.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.2.2 | Apply work.cover to the miss and rewrite by gaveUpCap_iff_stopped | 7.4.3.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.3 | cap_key_weighted weights the estimate by survival at the given mark | 7.4.3 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.3.1 | Enlarge the union of pool and the lifted joint footprint using rows | 7.4.3.3 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.3.2 | Weight PhiR 0 0 by the probability of markedLost = false | 7.4.3.3 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.4 | cap_marks_joint_lt sums the mark partition to obtain less than (58 / 10000) / 2^395 | 7.4.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.4.3.5 | Compute 58 / 10000 ≤ 1 for cap_tail_le and identify capPlan.lost by reduction | 7.4.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapTail2752.lean |
| 7.5 | Produce HasCappedRows for every sk, m and mark μ via rows_of_machine | 7 | 5 | w2 | med | L | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledMachine2752.lean |
| 7.5.1 | Construct MachineRows by machine_of_owner using LaunchSupply.of_returned and OwnerRows | 7.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperAssembly2752.lean |
| 7.5.1.1 | Supply launch paths at every successful root from 7.4.1 | 7.5.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperAssembly2752.lean |
| 7.5.1.2 | Fix D, cover, all one-block queries, table u, pair and top equality | 7.5.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperAssembly2752.lean |
| 7.5.1.3 | Fix sa, digest a and p with Digest.pick at the returned mark | 7.5.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperAssembly2752.lean |
| 7.5.2 | physicalOwners proves OwnerAt when row 0 is reached | 7.5 | 5 | w2 | med | L | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerPhysicalRows2752.lean |
| 7.5.2.1 | Carry.ownerReferenceBound uses paths, top and reach to place c below newCT 0 | 7.5.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerPhysicalRows2752.lean |
| 7.5.2.2 | Isolated.actualReady uses ret, top, pick, sa and c to fix inputs before replacement | 7.5.2 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerPhysicalRows2752.lean |
| 7.5.2.3 | Compute the three height widths 16, 32 and 64 and reduce physicalNumber to fixedPorts | 7.5.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerPhysicalRows2752.lean |
| 7.5.2.4 | Form hdr from one and split each replacement v into its draw and remainder | 7.5.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerPhysicalRows2752.lean |
| 7.5.2.5 | cell_read gives ReadsAtoms for the masked raw replacement on Atom.cell hdr one | 7.5.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledOwner2752.lean |
| 7.5.2.6 | Compare original and replaced tables outside the row by RingRows.Twin.installedOutside | 7.5.2 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerPhysicalRows2752.lean |
| 7.5.2.7 | Apply prepare at the replaced table under Good 0 and no overflow | 7.5.2 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerPhysicalRows2752.lean |
| 7.5.2.8 | Compare launch states across replacement by Carry.launch_eq and ret.initialIssue | 7.5.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerPhysicalRows2752.lean |
| 7.5.2.9 | ReadyOrder supplies the physical ordered prefix within its execution budget | 7.5.2 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledOwner2752.lean |
| 7.5.2.9.1 | Supply Ordered and the initial invariant on the selected order | 7.5.2.9 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledOwner2752.lean |
| 7.5.2.9.2 | Supply Prefix from ownerStart to the prepared state under the masked oracle | 7.5.2.9 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledOwner2752.lean |
| 7.5.2.9.3 | Prove zero padding and enough slots for the list | 7.5.2.9 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledOwner2752.lean |
| 7.5.2.9.4 | Bound n + b + 12265 times list length + 84845 by CYCLE_LIMIT | 7.5.2.9 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledOwner2752.lean |
| 7.5.3 | Carry.upper_execution proves UpperAt separately for each reached upper layer | 7.5 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperAssembly2752.lean |
| 7.5.3.1 | Instantiate at index 0 for layer 1 with its own header and reach proof | 7.5.3 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperAssembly2752.lean |
| 7.5.3.2 | Instantiate at index 1 for layer 2 with its own header and reach proof | 7.5.3 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperAssembly2752.lean |
| 7.5.3.3 | Instantiate at index 2 for layer 3 with its own header and reach proof | 7.5.3 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperAssembly2752.lean |
| 7.5.4 | MachineRows.installed splits the layer and produces the installed carry, root and events | 7.5 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledMachine2752.lean |
| 7.5.4.1 | OwnerAt.works uses the prepared order and response_mask at layer 0 | 7.5.4 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledOwner2752.lean |
| 7.5.4.2 | UpperAt.works transfers each upper order at layers 1 through 3 | 7.5.4 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledUpper2752.lean |
| 7.5.5 | InstalledRows.price obtains CapPriced for the refreshed tape | 7.5 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.5.1 | Compare failure on replacement against reach and failure on the reference via transfer | 7.5.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.5.2 | Use cap_vacuous when the row was never reached | 7.5.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.5.3 | Supply uniqueness and minimum length on a good root | 7.5.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.5.4 | Bound the old event using events.old | 7.5.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.5.5 | Bound bucket overflow using events.bucket | 7.5.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.5.6 | Bound excess length using events.extra | 7.5.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.5.7 | Rewrite packet_eq and use issue to exclude failure on the remaining inputs | 7.5.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.6 | rows2752 extends active pricing to every mark and covering table | 7.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.6.1 | Recover the mark and top pair via paint_pair on the ready state | 7.5.6 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.6.2 | Apply active.first at the selected digest and use the covered domain extension | 7.5.6 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.6.3 | Enlarge any input D by TargetStages.tableBound at N = 2^64 | 7.5.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.6.4 | Obtain rateDomain_covers on the enlarged table | 7.5.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.5.6.5 | Obtain rateDomain_one for every one-block query on the same table | 7.5.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogInstalledRows2752.lean |
| 7.6 | successful_sign_calls_of_boot proves at least 3217187 calls on each successful sign | 7 | 5 | w2 | med | L | bramcohen/astra-w17-owner-rows 7861ba0a8 SignCallFloor2752.lean |
| 7.6.1 | Supply boot by physicalBootGoal from bootOfBatch | 7.6 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogBootComplete2752.lean |
| 7.6.1.1 | installedBatchInsertion specializes batchOccupied to every in-range batch index | 7.6.1 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogBootComplete2752.lean |
| 7.6.1.1.1 | Match code, pc and input at the occupied batch entry | 7.6.1.1 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogHT3BatchOccupied2752.lean |
| 7.6.1.1.2 | Transport batch occupancy for index i under hi | 7.6.1.1 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogHT3BatchOccupied2752.lean |
| 7.6.2 | Turn ok into a successful execute exit using run_output_isSome_iff | 7.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignCallFloor2752.lean |
| 7.6.3 | Derive the initial scan from boot sk m h and success by toScan | 7.6 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignCallFloor2752.lean |
| 7.6.4 | exec_floor adds the startup and scan lower bounds | 7.6 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignCallFloor2752.lean |
| 7.6.4.1 | scan_credit peels 380723 calls from entry PC 0x1000 to the first scan | 7.6.4 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogFloorStart2752.lean |
| 7.6.4.2 | scan_floor forces at least 2838648 calls from a live scan to success | 7.6.4 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogFloorScan2752.lean |
| 7.6.4.2.1 | Induct on remaining scans using the live inequality at the base | 7.6.4.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogFloorScan2752.lean |
| 7.6.4.2.2 | Peel the preparation, hash and dispatch span without losing success | 7.6.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogFloorScan2752.lean |
| 7.6.4.2.3 | Recurse on an unpaid retry and exclude a closed reject by no_success | 7.6.4.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogFloorScan2752.lean |
| 7.6.4.2.4 | Recurse on a reached paid cut or exclude its reject case | 7.6.4.2 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogFloorScan2752.lean |
| 7.6.4.2.5 | If no cut is reached, paid_fill supplies a segment with the required floor | 7.6.4.2 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogFloorScan2752.lean |
| 7.6.4.3 | Compute 380723 + 2838648 = 3219371 ≥ 3217187 | 7.6.4 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignCallFloor2752.lean |
| 7.6.5 | Return to machinePrograms via calls_map and FloorBridge.run_calls | 7.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignCallFloor2752.lean |
| 7.7 | Close total termination on every hash and input by Reserve.termination_of_witness | 7 | 4 | w2 | high | L | bramcohen/w12-cap-walk df3dfa691 LogCapOwnerMeter2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.7.1 | Supply key from KeygenTie.keyEvidence and transfer key_local as in 7.1 | 7.7 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752KeygenTieFull.lean |
| 7.7.1.1 | Obtain keyEnd from Keygen.total_and_terminates with path and fits | 7.7.1 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserveWitness2752.lean |
| 7.7.2 | Supply verify_terminates at the unchanged verifier | 7.7 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapSubmission2752.lean |
| 7.7.2.1 | Reuse the fixed verifier path for all inputs including malformed buffers | 7.7.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapSubmission2752.lean |
| 7.7.3 | Construct paths giving Reserve.Witness for every h and x with one common tree and mark | 7.7 | 4 | w2 | high | L | bramcohen/w12-cap-walk df3dfa691 LogCapOwnerMeter2752.md + Reserve.Witness ccebffd66 · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.7.3.1 | packed_metered supplies top at 609051 blocks and 7299987591 ordinary cycles | 7.7.3 | 5 | w2 | med | M | bramcohen/w12-cap-meter 86debc546 SignLogCapMeterPrice2752.lean |
| 7.7.3.1.1 | tree_price and walk_price count the tree entry and complete walk | 7.7.3.1 | 5 | w2 | med | M | bramcohen/w12-cap-meter 86debc546 SignLogCapMeterSegment2752.lean |
| 7.7.3.1.2 | common_price passes the measured allowance to packed_of_price | 7.7.3.1 | 5 | w2 | med | S | bramcohen/w12-cap-meter 86debc546 SignLogCapMeterPrice2752.lean |
| 7.7.3.2 | Supply CountedSupply for every i, j and lower layer by lower_supply | 7.7.3 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean + astra-w22-a5reach 53ba43e3d installedSupply |
| 7.7.3.2.1 | Use oriented_supply to turn lower_after into a counted report | 7.7.3.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean |
| 7.7.3.2.2 | Supply the HT2 entry, result and continuation for every reached search | 7.7.3.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapPaidWitness2752.lean |
| 7.7.3.2.2.1 | Instantiate lower_after at HT2 and preserve the table through oriented_report | 7.7.3.2.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean |
| 7.7.3.2.3 | Supply the HT1 entry, result and continuation for every reached search | 7.7.3.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapPaidWitness2752.lean |
| 7.7.3.2.3.1 | Instantiate lower_after at HT1 on the paid decode and current retry state | 7.7.3.2.3 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean |
| 7.7.3.2.4 | Supply the HT0 entry and leave with Tables for the owner handoff | 7.7.3.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapPaidWitness2752.lean |
| 7.7.3.2.4.1 | Instantiate lower_after at HT0 with the decoder tables before the ring | 7.7.3.2.4 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean |
| 7.7.3.2.5 | Construct OrientedAfter for any leaf builder via lower_search and first_entry | 7.7.3.2 | 5 | w2 | med | M | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean |
| 7.7.3.2.5.1 | LogHeap.Meter.finish_entry supplies a metered path with remaining block and ordinary prices | 7.7.3.2.5 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean |
| 7.7.3.2.5.2 | Transfer the frame, padding, stop and Again invariant through lower_search | 7.7.3.2.5 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean |
| 7.7.3.2.5.3 | Compute 40 + setupCost l ≤ 200000 and identify the two work prices by cases | 7.7.3.2.5 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean |
| 7.7.3.2.5.4 | Supply the initial meter with b ≤ twice totalRecords and the ordinary price bound | 7.7.3.2.5 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerSupply2752.lean |
| 7.7.3.2.6 | oriented_report consumes Request, Tables and OrientedAfter at the paid row | 7.7.3.2 | 5 | w2 | med | M | bramcohen/w12-cap-walk df3dfa691 SignLogCapOfferSupply2752.lean |
| 7.7.3.2.6.1 | Build the leaf and recover the PC, environment, zero padding and saved fields | 7.7.3.2.6 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOfferSupply2752.lean |
| 7.7.3.2.6.2 | Initialize search with positive slots and padding below 14 | 7.7.3.2.6 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOfferSupply2752.lean |
| 7.7.3.2.6.3 | Compose the oriented loop with the builder and recover Report, Preserved and Tables | 7.7.3.2.6 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOfferSupply2752.lean |
| 7.7.3.2.6.4 | Reserve 3082492 ordinary cycles from the row budget for external work | 7.7.3.2.6 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOfferSupply2752.lean |
| 7.7.3.3 | Construct owner giving OwnerWithDecode at every i and j | 7.7.3 | 4 | w2 | high | L | bramcohen/w12-cap-walk df3dfa691 LogCapOwnerMeter2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.7.3.3.1 | Carry two seed words and 27 log words to Start through row, clear and dispatch | 7.7.3.3 | 5 | w2 | med | M | bramcohen/w12-cap-walk df3dfa691 SignLogCapOwnerStart2752.lean |
| 7.7.3.3.1.1 | Start.search carries SearchStart for the actual height | 7.7.3.3.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOwnerStart2752.lean |
| 7.7.3.3.1.2 | Start.installed records the installer at dispatch | 7.7.3.3.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOwnerStart2752.lean |
| 7.7.3.3.1.3 | Start.retry preserves retry data through side_dispatch | 7.7.3.3.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOwnerStart2752.lean |
| 7.7.3.3.2 | Prove Walk for Source and Start on the same paid visit within 1938936 blocks and 655300207 ordinary cycles | 7.7.3.3 | 4 | w2 | high | L | bramcohen/w12-cap-walk df3dfa691 LogCapOwnerMeter2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.7.3.3.2.1 | Account for the linear partner scan and both cursor writes | 7.7.3.3.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkPartner2752.lean |
| 7.7.3.3.2.2 | Retain the retry fields across every continuing owner search | 7.7.3.3.2 | 4 | w2 | high | M | bramcohen/w12-cap-walk df3dfa691 LogCapOwnerMeter2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.7.3.3.2.2.1 | Carry the physical invariant over protected seed and log addresses through cursor updates | 7.7.3.3.2.2 | 4 | w2 | high | M | bramcohen/w12-cap-walk df3dfa691 LogCapOwnerMeter2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.7.3.3.2.3 | Prove the Returned condition on each exit within the common charge | 7.7.3.3.2 | 4 | w2 | high | M | bramcohen/w12-cap-walk df3dfa691 LogCapOwnerMeter2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.7.3.3.2.4 | Prove numeric OwnerWalk.room separately for heights 4, 5 and 6 | 7.7.3.3.2 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkBudget2752.lean |
| 7.7.3.3.2.4.1 | Compute 1678004 blocks and 623781480 ordinary cycles at height 4 | 7.7.3.3.2.4 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkBudget2752.lean |
| 7.7.3.3.2.4.2 | Compute 1627284 blocks and 604194552 ordinary cycles at height 5 | 7.7.3.3.2.4 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkBudget2752.lean |
| 7.7.3.3.2.4.3 | Compute 1861812 blocks and 625627352 ordinary cycles at height 6 | 7.7.3.3.2.4 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkBudget2752.lean |
| 7.7.3.3.2.4.4 | Include 77124 additional blocks and 15168175 ordinary cycles within both ceilings | 7.7.3.3.2.4 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkBudget2752.lean |
| 7.7.3.3.2.5 | Sum cumulative charges along every prefix including the last incomplete request | 7.7.3.3.2 | 4 | w2 | high | M | bramcohen/w12-cap-walk df3dfa691 LogCapOwnerMeter2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.7.3.3.2.6 | Deduce termination from positive instruction progress and the uniform prefix bound | 7.7.3.3.2 | 3 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 LogCapOwnerMeter2752.md |
| 7.7.3.3.2.7 | Derive Walk from initial states and progress of the live edge relation | 7.7.3.3.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkEntry2752.lean |
| 7.7.3.3.2.8 | Clear both owner banks and preserve the peer across publication | 7.7.3.3.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkBank2752.lean |
| 7.7.3.3.2.9 | Transport W8 active validity through the W12 counted walk | 7.7.3.3.2 | 4 | w2 | high | M | bramcohen/w2-a5-census 0e21823da SignerActiveCache2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.7.3.3.2.9.1 | Keep the depth word for Store.leaf and pass its owner bound through Slots.tip | 7.7.3.3.2.9 | 3 | w2 | med | S | bramcohen/w2-a5-census 0e21823da SignerActiveCache2752.md |
| 7.7.3.3.2.9.2 | Rewrite activity at Cached.args and pass through both advancePrice calls | 7.7.3.3.2.9 | 3 | w2 | med | S | bramcohen/w2-a5-census 0e21823da SignerActiveCache2752.md |
| 7.7.3.3.2.9.3 | Apply the quarter key activity argument in WalkHalf.halfPrice | 7.7.3.3.2.9 | 3 | w2 | med | S | bramcohen/w2-a5-census 0e21823da SignerActiveCache2752.md |
| 7.7.3.3.3 | Apply close on Returned and compose the owner continuation | 7.7.3.3 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOwnerClose2752.lean |
| 7.7.3.3.3.1 | On selection compose selected_segment with log_layout, tail_code and the installed reject path | 7.7.3.3.3 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOwnerClose2752.lean |
| 7.7.3.3.3.2 | On retry restore the link PC and stack at status 0 or 4 and close by exit | 7.7.3.3.3 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOwnerClose2752.lean |
| 7.7.4 | Reserve.Witness.local_run yields Local from top, parts and owner | 7.7 | 5 | w2 | med | M | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserveWitness2752.lean |
| 7.7.4.1 | entry_with_reserve prices setup at 609052 blocks and 7300043125 ordinary cycles | 7.7.4 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserveWitness2752.lean |
| 7.7.4.2 | Ready.active supplies active at each ready cut | 7.7.4 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserveWitness2752.lean |
| 7.7.4.3 | Pay.active supplies paying at each paid cut | 7.7.4 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserveWitness2752.lean |
| 7.7.4.4 | scan installed.back charges one block and 425 ordinary cycles per scan | 7.7.4 | 5 | w2 | med | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserveWitness2752.lean |
| 7.7.4.5 | Pay.rows_with_decode supplies paid using the same parts and owner | 7.7.4 | 5 | w2 | med | M | bramcohen/w12-cap-walk df3dfa691 SignLogCapPaidWitness2752.lean |
| 7.7.4.5.1 | Recover the paid scan, selected place, Paying state and decode of 310 steps at 424 ordinary cycles | 7.7.4.5 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapPaidWitness2752.lean |
| 7.7.4.5.2 | Compose HT2 and launch within 2100738 blocks and 718329201 ordinary cycles | 7.7.4.5 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapPaidWitness2752.lean |
| 7.7.4.5.3 | Compose HT1 within 2210764 blocks and 695328043 ordinary cycles | 7.7.4.5 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapPaidWitness2752.lean |
| 7.7.4.5.4 | Compose HT0 within 1866859 blocks and 671974160 ordinary cycles | 7.7.4.5 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapPaidWitness2752.lean |
| 7.7.4.5.5 | Carry Ring and Tables into owner within 2746229 blocks and 688266438 ordinary cycles | 7.7.4.5 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapPaidWitness2752.lean |
| 7.7.4.5.6 | Sum the four consecutive allowances with Rows.exact_cost | 7.7.4.5 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapRows2752.lean |
| 7.7.4.6 | reject installed.exit terminates from PC 0x136c within zero blocks and three ordinary cycles | 7.7.4 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserveWitness2752.lean |
| 7.7.5 | Loop.close uses the moving guard and both remaining-budget inequalities | 7.7 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserve2752.lean |
| 7.7.5.1 | For j below 15 and i + 2^21 j below 2^25, deduct a scan before either branch | 7.7.5 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserve2752.lean |
| 7.7.5.2 | Compute the remaining allowance after skip at (i+1,j) | 7.7.5 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserve2752.lean |
| 7.7.5.3 | Compute the allowance after payment at (i+1,j+1) including 8924590 blocks and 2773897842 ordinary cycles | 7.7.5 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserve2752.lean |
| 7.7.5.4 | Compute totals of 138672206 blocks and 50692089955 ordinary cycles giving 68719476735 cycles | 7.7.5 | 5 | w2 | low | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserve2752.lean |
| 7.8 | Derive the signing compression moment for each fixed secret from the installed trace comparisons | 7 | 4 | w2 | high | L | bramcohen/w2-a5-census e2055d5c3 SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.1 | Apply SignLogCapMomentAverage2752.average with path, fit, cover, key, covers, setup, laws, replay and owner | 7.8 | 5 | w2 | med | S | bramcohen/w12-cap-rate d4afffb0a SignLogCapMomentAverage2752.lean |
| 7.8.1.1 | Use keygen path and fit from 7.2.3 and 7.2.4 | 7.8.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752KeygenTieFull.lean |
| 7.8.1.2 | Supply cover by including the lifted keygen tree footprint in D | 7.8.1 | 3 | w2 | low | S | bramcohen/w12-cap-rate d4afffb0a LogCapMoment2752.md |
| 7.8.1.3 | Supply key by the keygen moment at BUDGET_KEYGEN using Local.budget_iff and cost | 7.8.1 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Top2752KeygenTieFull.lean |
| 7.8.1.4 | Supply covers for every m by taking the finite union of sign footprints before sampling | 7.8.1 | 3 | w2 | low | S | bramcohen/w12-cap-rate d4afffb0a LogCapMoment2752.md |
| 7.8.1.5 | Set count to the actual charge at the extended table and prove dominates by reflexivity | 7.8.1 | 5 | w2 | low | S | bramcohen/w12-cap-rate d4afffb0a SignLogCapMomentAverage2752.lean |
| 7.8.2 | tree_rate lowers the rate on the unconditional enlarged table | 7.8 | 5 | w2 | med | S | bramcohen/w12-cap-rate d4afffb0a SignLogCapMoment2752.lean |
| 7.8.2.1 | Compute the exponent ratio 395263 / 3744996 strictly between zero and one | 7.8.2 | 5 | w2 | low | S | bramcohen/w12-cap-rate d4afffb0a SignLogCapMoment2752.lean |
| 7.8.2.2 | Apply lower_rate at the tree cost with reference exponent 395260 | 7.8.2 | 5 | w2 | med | S | bramcohen/w12-cap-rate d4afffb0a SignLogCapMoment2752.lean |
| 7.8.3 | Supply setup by constructing SetupTrace at the actual trace | 7.8 | 4 | w2 | high | L | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.3.1 | Bound fee 0 by treeCost + 1 on a successful root, matching repeated calls | 7.8.3 | 4 | w2 | high | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.3.1.1 | Compare the HT3 execution with the mapped keygen tree on both passes | 7.8.3.1 | 4 | w2 | high | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.3.2 | Bound fee 0 on a missing root, including each early return | 7.8.3 | 4 | w2 | high | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.3.2.1 | Compare each missing-root prefix to the corresponding stopped keygen tree | 7.8.3.2 | 4 | w2 | high | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.3.3 | Establish initial as stopped or live at level zero | 7.8.3 | 3 | w2 | low | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.8.3.4 | Establish terminal at 2^25 by the scan guard | 7.8.3 | 3 | w2 | low | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.8.3.5 | Establish dominates by charging every physical operation through the final output or rejection | 7.8.3 | 4 | w2 | high | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.3.5.1 | Close the selected owner suffix at zero blocks after charging the successful callback | 7.8.3.5 | 3 | w2 | med | S | bramcohen/w2-a5-census 29dcf1cc2 SignerSelectedExit2752.md |
| 7.8.3.5.1.1 | Include the last offer query, judge and return within the one-block debit | 7.8.3.5.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkOffer2752.lean |
| 7.8.3.5.1.2 | Apply the selected continuation at a paid edge under the child and no-veto premises | 7.8.3.5.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkPay2752.lean |
| 7.8.3.5.1.3 | Extract the returned codec, path length and ready opening from SelectedReturn | 7.8.3.5.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogOwnerRow2752.lean |
| 7.8.3.5.1.4 | Close rejection at PC 0x136c with zero blocks | 7.8.3.5.1 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapGuard2752.lean |
| 7.8.3.5.1.5 | Close packing failure with status_fail | 7.8.3.5.1 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogOwnerStatus2752.lean |
| 7.8.3.5.1.6 | Close packing success with status_pass | 7.8.3.5.1 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogOwnerStatus2752.lean |
| 7.8.3.5.1.7 | Specialize selected_segment to False with 84945 ordinary cycles | 7.8.3.5.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogOwnerCycles2752.lean |
| 7.8.3.5.1.8 | Bound actual remaining compressions by FixedSegment.sound at any remaining fuel | 7.8.3.5.1 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 VerificationFixedHash.lean |
| 7.8.3.5.2 | Close either retry status up to the next cut with zero further blocks | 7.8.3.5 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapOwnerClose2752.lean |
| 7.8.4 | Instantiate the numeric Sheet at all 15 live levels | 7.8 | 3 | w2 | med | M | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.4.1 | Compute nonneg for all three gain factors | 7.8.4 | 3 | w2 | low | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.4.2 | Compute start from V₀ ≤ 20323.937922 ≤ 20324 with the four-stage surcharge | 7.8.4 | 3 | w2 | low | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.4.3 | Check step at each level with upward rounding and positive denominators | 7.8.4 | 3 | w2 | low | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.4.4 | Bound R by 1 + 29613841 / 10^13 and compute upward powers by repeated squaring | 7.8.4 | 3 | w2 | low | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.4.5 | Pay the hard success surcharge Dᵢ Bᵢ at all four stages and compare the terminal estimate to 65536 | 7.8.4 | 3 | w2 | low | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.4.6 | Check the optional zero-block suffix and a uniform margin of 154 blocks per paid attempt | 7.8.4 | 3 | w2 | low | S | bramcohen/w2-a5-census 29dcf1cc2 SignerSelectedExit2752.md |
| 7.8.5 | Prove StageLaws on the same finite sample and trace | 7.8 | 4 | w2 | high | M | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.1 | Freeze both fee and status after stopping to keep the quote unchanged | 7.8.5 | 3 | w2 | low | S | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md |
| 7.8.5.2 | Bound skip by the level-dependent mass including previous exclusions | 7.8.5 | 3 | w2 | med | M | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md |
| 7.8.5.3 | Set the first upper account using gain 0 and loss 0 after the owner estimate | 7.8.5 | 3 | w2 | low | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.8.5.4 | Set the second upper account using gain 1 and loss 1 | 7.8.5 | 3 | w2 | low | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.8.5.5 | Bound the actual fresh charge by the HT2 account using all four conditional laws | 7.8.5 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.5.1 | Bound the fresh HT2 success and failure indicators under exposed replies | 7.8.5.5 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.5.1.1 | Identify the HT2 tree, tip weight and two child tables | 7.8.5.5.1 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowTables2P3.lean |
| 7.8.5.5.1.2 | Check the HT2 root bill at the screened count | 7.8.5.5.1 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowTables2Root.lean |
| 7.8.5.5.1.3 | Bound the HT2 root with the 47325 block fee and strict multiplier | 7.8.5.5.1 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowTables2Root.lean |
| 7.8.5.5.1.4 | Combine HT2 setup and first-list cost through the last offer at 617736 plus the geometric factor | 7.8.5.5.1 | 3 | w2 | med | S | bramcohen/w2-a5-census a99b5562b SignerHTPrice2752.md |
| 7.8.5.5.1.5 | Identify HT2 actual packets, carry and conditional charge up to the first defect | 7.8.5.5.1 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.5.2 | Bound the fresh HT1 indicators after observing HT2 | 7.8.5.5 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.5.2.1 | Identify the HT1 tree, tip weight and two child tables | 7.8.5.5.2 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowTables1P6.lean |
| 7.8.5.5.2.2 | Check the HT1 root bill at the screened count | 7.8.5.5.2 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowTables1Root.lean |
| 7.8.5.5.2.3 | Bound the HT1 root with the 52775 block fee and strict multiplier | 7.8.5.5.2 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowTables1Root.lean |
| 7.8.5.5.2.4 | Combine HT1 setup and first-list cost through the last offer at 970458 plus the geometric factor | 7.8.5.5.2 | 3 | w2 | med | S | bramcohen/w2-a5-census a99b5562b SignerHTPrice2752.md |
| 7.8.5.5.2.5 | Identify HT1 actual packets, carry and conditional charge up to the first defect | 7.8.5.5.2 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.5.3 | Bound the fresh HT0 indicators after observing HT2 and HT1 | 7.8.5.5 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.5.3.1 | Identify the HT0 tree, tip weight and two child tables | 7.8.5.5.3 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowTables0P3.lean |
| 7.8.5.5.3.2 | Check the HT0 root bill at the screened count | 7.8.5.5.3 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowTables0Root.lean |
| 7.8.5.5.3.3 | Bound the HT0 root with the 46327 block fee and strict multiplier | 7.8.5.5.3 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowTables0Root.lean |
| 7.8.5.5.3.4 | Combine HT0 setup and first-list cost through the last offer at 616738 plus the geometric factor | 7.8.5.5.3 | 3 | w2 | med | S | bramcohen/w2-a5-census a99b5562b SignerHTPrice2752.md |
| 7.8.5.5.3.5 | Identify HT0 actual packets, carry and conditional charge up to the first defect | 7.8.5.5.3 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.5.4 | Bound the actual fresh owner indicators using 7.8.7.2 under the incoming carry | 7.8.5.5 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.5.4.1 | Transfer old ordinal values to the projected owner function tape preserving its uniform marginal | 7.8.5.5.4 | 3 | w2 | med | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md |
| 7.8.5.5.4.2 | Coarsen each endpoint without losing the matching bits | 7.8.5.5.4 | 5 | w2 | low | S | main 9b5586cc3 Uniform2754CallsChain.lean |
| 7.8.5.5.4.3 | Verify balanced low residues through nine bits | 7.8.5.5.4 | 5 | w2 | low | S | main 9b5586cc3 Alias29Scan.lean |
| 7.8.5.5.4.4 | Bound demanded cold fills by the two all-matching private prefix lengths | 7.8.5.5.4 | 3 | w2 | med | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md |
| 7.8.5.5.4.5 | Pay Weighted.offered using ownerPrice at the screened mean | 7.8.5.5.4 | 5 | w2 | med | S | main 9b5586cc3 Uniform2752OwnerTables.lean |
| 7.8.5.5.4.6 | Combine width-specific fixed overhead and the exact fee via links | 7.8.5.5.4 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752StrictCalls.lean |
| 7.8.5.5.4.7 | Match the actual owner search through success to needed on the old good event | 7.8.5.5.4 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.5.5 | Sum the two outcomes after conditioning separately on each successful fibre | 7.8.5.5 | 3 | w2 | med | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.8.5.5.6 | Split each success price into the old good prefix and exceptional mass under the stage comparison | 7.8.5.5 | 3 | w2 | med | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.5.5.7 | Multiply the enlarged shortage term by the old miss bound on independent nondraw arrays | 7.8.5.5 | 3 | w2 | med | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.5.5.8 | Sum the two-sided 257-entry overflow term over the buckets of both children | 7.8.5.5 | 3 | w2 | low | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.5.5.9 | Compare the joint fresh charge with the HT2 expression after summing over widths | 7.8.5.5 | 3 | w2 | med | S | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md |
| 7.8.5.5.10 | Establish the strict geometric price on the independent old HT arrays | 7.8.5.5 | 3 | w2 | med | M | bramcohen/w2-a5-census a99b5562b SignerHTPrice2752.md |
| 7.8.5.5.10.1 | Derive Table by Cert.sound for each certified child | 7.8.5.5.10 | 5 | w2 | med | S | main 9b5586cc3 Uniform2752ChildRepairTree.lean |
| 7.8.5.5.10.2 | Induct on Levels after exposing each parent rectangle before the child costs | 7.8.5.5.10 | 3 | w2 | med | S | bramcohen/w2-a5-census a99b5562b SignerHTPrice2752.md |
| 7.8.5.5.10.3 | Enclose R times 2^64 by zS_rate for the two certificate endpoints | 7.8.5.5.10 | 5 | w2 | low | S | main 9b5586cc3 Alias29SearchRates.lean |
| 7.8.5.5.10.4 | Obtain positivity and the upper bound one for the tilted parameter | 7.8.5.5.10 | 5 | w2 | low | S | main 9b5586cc3 Uniform2754ChainServiceNewJoint.lean |
| 7.8.5.5.10.5 | Apply geo_tilt to truncated offers including exhaustion | 7.8.5.5.10 | 5 | w2 | low | S | main 9b5586cc3 Alias29PortGeo.lean |
| 7.8.5.5.10.6 | Bound demand past a rectangle by geo_pT | 7.8.5.5.10 | 5 | w2 | low | S | main 9b5586cc3 Alias29PortGeo.lean |
| 7.8.5.5.10.7 | Show the survival curve is antitone by extending both lists | 7.8.5.5.10 | 5 | w2 | low | S | main 9b5586cc3 Alias29PortJoint.lean |
| 7.8.5.5.10.8 | Instantiate sv_le on Fin d for each nonbinary modulus | 7.8.5.5.10 | 5 | w2 | low | S | main 9b5586cc3 Alias29PortGeo.lean |
| 7.8.5.5.10.9 | Telescope the monotone child table increments through the last possible half-step | 7.8.5.5.10 | 3 | w2 | low | S | bramcohen/w2-a5-census a99b5562b SignerHTPrice2752.md |
| 7.8.5.5.10.10 | Pay the telescoped sum by checkBill_ok with actual left and right tables | 7.8.5.5.10 | 5 | w2 | med | S | main 9b5586cc3 Uniform2754ChainServiceNewJoint.lean |
| 7.8.5.5.10.11 | Count at most 1023 groups of at most 21976 words on the old profile | 7.8.5.5.10 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752LowClashCounts.lean |
| 7.8.5.5.10.12 | Pay the product of residue density bounds out of the root allowance | 7.8.5.5.10 | 3 | w2 | low | S | bramcohen/w2-a5-census a99b5562b SignerHTPrice2752.md |
| 7.8.5.5.11 | Sum the shortage, repeat and refusal events on the unrevealed product | 7.8.5.5 | 3 | w2 | med | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md |
| 7.8.5.5.11.1 | Count screened offers for every legal carry using screened_card | 7.8.5.5.11 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752DrawCount.lean |
| 7.8.5.5.11.2 | Count all hits by accept_card with the constant true test | 7.8.5.5.11 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752DrawCount.lean |
| 7.8.5.5.11.3 | Bound each old HT charged join and the count of such joins | 7.8.5.5.11 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752Trees.lean |
| 7.8.5.5.11.4 | Bound the old owner shortage at all three widths | 7.8.5.5.11 | 5 | w2 | low | S | main 9b5586cc3 Uniform2754Shortage.lean |
| 7.8.5.5.11.5 | Bound the extra owner shortages with their multiplicities | 7.8.5.5.11 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752CapsRedesign.lean |
| 7.8.5.5.11.6 | Bound the extra HT0 shortages including incomplete residues | 7.8.5.5.11 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752CapsRedesign.lean |
| 7.8.5.5.11.7 | Count full prospective repeats by site, ordinal pair and degree | 7.8.5.5.11 | 3 | w2 | low | S | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md |
| 7.8.5.5.12 | Match actual judge inputs to the screened law and stop at the first accepted ordinal | 7.8.5.5 | 3 | w2 | high | M | bramcohen/w2-a5-census d4964fd07 SignerCarryGate2752.md |
| 7.8.5.5.12.1 | Obtain LaunchSupply from the top-root return for each table | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperStartup2752.lean |
| 7.8.5.5.12.2 | Preserve the canonical launch under one classified row replacement | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperLaunch2752.lean |
| 7.8.5.5.12.3 | Compute HT2 carry as the HT3 label modulo 55304 even with zero rowTarget | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperLaunch2752.lean |
| 7.8.5.5.12.4 | Equate the actual top carry word to the base and chosen model words | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5TopTarget2752.lean |
| 7.8.5.5.12.5 | Use the installed top target when launching the isolated HT2 comparison | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogLowerReturnLead2752.lean |
| 7.8.5.5.12.6 | Bound the outgoing target of any successful recorded upper search | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperRecorded2752.lean |
| 7.8.5.5.12.7 | Specialize previous_bound to the reached HT1 and HT0 inputs | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogUpperRecorded2752.lean |
| 7.8.5.5.12.8 | Bound the r1 output by newCT 0 on an owner launch | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerReferenceCarry2752.lean |
| 7.8.5.5.12.9 | Derive AlignedAt on both return flags under the heap model comparisons | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogLowerReturnResult2752.lean |
| 7.8.5.5.12.10 | Use the selected path and SameCells to identify the next target via same_target | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogReturnReports2752.lean |
| 7.8.5.5.12.11 | Carry the target agreement through productOfReturns | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogA5Returns2752.lean |
| 7.8.5.5.12.12 | Use the legal r1 carry in the isolated owner construction | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerPhysicalRows2752.lean |
| 7.8.5.5.12.13 | Preserve the actual offer answer under the permitted projection | 7.8.5.5.12 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapProjection2752.lean |
| 7.8.5.5.12.14 | Derive the owner heap from the emission and resumption fields | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapOfferModels2752.lean |
| 7.8.5.5.12.15 | Identify matchOffer and strictHit with the actual cutoff, carry and unrank tests | 7.8.5.5.12 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapGate2752.lean |
| 7.8.5.5.12.16 | Keep a nonempty winning suffix after a miss or a nonterminal refusal | 7.8.5.5.12 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapGate2752.lean |
| 7.8.5.5.12.17 | Derive the upper status from the answer and decode table | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOfferBody2752.lean |
| 7.8.5.5.12.18 | Derive the owner status from the answer and owner table | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerBody2752.lean |
| 7.8.5.5.12.19 | Obtain an upper selection or Again with the updated pad and slot bounds | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapWin2752.lean |
| 7.8.5.5.12.20 | Iterate the ordered upper callbacks through a winning prefix | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapWalk2752.lean |
| 7.8.5.5.12.21 | Obtain Done on a winning owner callback under the actual carry and answer | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerOrdered2752.lean |
| 7.8.5.5.12.22 | Remove one slot and preserve Wins on every continuing owner callback | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerGate2752.lean |
| 7.8.5.5.12.23 | Derive a typed return from the ordered owner prefix | 7.8.5.5.12 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerFirstPass2752.lean |
| 7.8.5.5.12.24 | Identify the exact draw count up to selection including a hit on the last slot | 7.8.5.5.12 | 3 | w2 | med | S | bramcohen/w2-a5-census d4964fd07 SignerCarryGate2752.md |
| 7.8.5.6 | Prove unexposed coordinates remain uniform conditional on each complete charged transcript | 7.8.5 | 4 | w2 | high | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.6.1 | Partition on setup and completed replies so that T and the saved history are fixed | 7.8.5.6 | 4 | w2 | high | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.6.2 | Read the retained length j and live counter bound at ScanAt | 7.8.5.6 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapState2752.lean |
| 7.8.5.6.3 | Identify the actual call as index entry h n | 7.8.5.6 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapScan2752.lean |
| 7.8.5.6.4 | Separate all earlier scan coordinates at fixed seed even across wrap | 7.8.5.6 | 5 | w2 | low | S | main 9b5586cc3 HonestSaltWire.lean |
| 7.8.5.6.5 | Exclude current message reads given physical call coverage and the tag restriction | 7.8.5.6 | 4 | w2 | high | M | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.6.5.1 | Cover each remaining physical call by a non-3 header or inclusion in a transferred off-message list, including discarded calls | 7.8.5.6.5 | 1 | w2 | high | M | bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.5.6.6 | Apply the history filter with the bitmap, limits and log premises | 7.8.5.6 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapScan2752.lean |
| 7.8.5.6.7 | Identify the installed filter with selectPhys | 7.8.5.6 | 5 | w2 | low | S | bramcohen/w12-cap-walk df3dfa691 SignLogLoop2752.lean |
| 7.8.6 | Derive Replay at each level from installed outcomes, hard prefix prices and fresh tail inequalities | 7.8 | 4 | w2 | high | M | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.6.1 | Compare successful flags on the shared upper prefix via shared_fails_low | 7.8.6 | 5 | w2 | med | M | bramcohen/astra-w17-owner-rows 7861ba0a8 SignRowsReplay2752.lean |
| 7.8.6.1.1 | Use shared_upper to find a record that passed all stages above the shared stratum | 7.8.6.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignRows2752.lean |
| 7.8.6.1.2 | Compare outer success flags for the two digests under Shares 3 | 7.8.6.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogTarget2752.lean |
| 7.8.6.1.3 | Compare outgoing carry3 under Shares 2 before applying ok2 | 7.8.6.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogTarget2752.lean |
| 7.8.6.1.4 | Compare outgoing carry2 under Shares 1 before applying ok1 | 7.8.6.1 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogTarget2752.lean |
| 7.8.6.1.5 | Use the location bounds to transport the comparisons between locked and refreshed tables | 7.8.6.1 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignRowsReplay2752.lean |
| 7.8.6.2 | Exclude any later selection matching a retained earlier failure at its failing address | 7.8.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Uniform2752PhysJob.lean |
| 7.8.6.3 | Compare overflow and reset for two visits satisfying the matching directory conditions | 7.8.6 | 3 | w2 | med | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.6.3.1 | Preserve locked oracle answers and clear mutable head arrays on each visit | 7.8.6.3 | 3 | w2 | med | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.8.6.3.2 | Clear both arrays of 128 head pointers and x26 in 390 ordinary steps | 7.8.6.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogHeadClear2752.lean |
| 7.8.6.3.3 | Apply the clear routine on each upper entry using install | 7.8.6.3 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogHeadInstall2752.lean |
| 7.8.6.3.4 | Apply Inventory.clear_heads on owner entry with the owner root pointer | 7.8.6.3 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerHeads2752.lean |
| 7.8.6.3.5 | Update each directory under Directory.insert through 256 admissible records | 7.8.6.3 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapDirectory2752.lean |
| 7.8.6.3.6 | Compare the refusal on a 257th distinct record in the same full bucket in both visits | 7.8.6.3 | 3 | w2 | low | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.6.3.6.1 | Accept requires chain length strictly below the counter and unequal values at every earlier slot | 7.8.6.3.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogHeadChain2752.lean |
| 7.8.6.3.6.2 | indexed_exact produces Outcome at counter 256 in at most 2567 ordinary steps | 7.8.6.3.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogHeadAppendExact2752.lean |
| 7.8.6.3.6.3 | Outcome.miss preserves memory and transfers control to the masked link plus 624 | 7.8.6.3.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogHeadAppend2752.lean |
| 7.8.6.3.7 | Discharge the entry layout and chain premises at each actual indexed call on a replay | 7.8.6.3 | 3 | w2 | med | S | bramcohen/w2-a5-census b8f020cba SignerCacheBudget2752.md |
| 7.8.6.3.7.1 | Obtain Indexed and the empty arena at the actual First state | 7.8.6.3.7 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerBoot2752.lean |
| 7.8.6.3.7.2 | Transport the arena through continuing callbacks | 7.8.6.3.7 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerArena2752.lean |
| 7.8.6.3.7.3 | Split deep saves from saves on root children 2 and 3 | 7.8.6.3.7 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerCommit2752.lean |
| 7.8.6.3.7.4 | Preserve the banks through hashing and stage a fresh record | 7.8.6.3.7 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerIndexed2752.lean |
| 7.8.6.3.7.5 | Choose distinct resident banks at j and 5−j | 7.8.6.3.7 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerStage2752.lean |
| 7.8.6.3.7.6 | Establish the bounded append outcome within 256 iterations | 7.8.6.3.7 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapLowerCalls2752.lean |
| 7.8.6.4 | Include every revisit in the conditional shared price using the reserve bounds | 7.8.6 | 3 | w2 | med | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.8.6.5 | Use actual prior failures on the same hash without imposing the 26-count ReadyPhys premise | 7.8.6 | 3 | w2 | med | S | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md |
| 7.8.6.5.1 | Recover earlier passing flags via compose_eval and passed | 7.8.6.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignRowsStages2752.lean |
| 7.8.6.6 | Exclude earlier reached addresses at every fresh tail stage via shared_unreached | 7.8.6 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignRows2752.lean |
| 7.8.6.7 | Bound shared mass jointly across widths by j times strat i | 7.8.6 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752PhysSelect.lean |
| 7.8.6.8 | Apply the conditional fresh inequalities to the new carry after charging every repeated stage | 7.8.6 | 3 | w2 | med | S | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md |
| 7.8.6.9 | Sum with the entire incoming fee and compare to weight times Sheet.shared | 7.8.6 | 3 | w2 | low | S | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md |
| 7.8.7 | Set the owner account to W times the sheet owner coefficient | 7.8 | 3 | w2 | low | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.8.7.1 | Use the actual width price at fixed digest before averaging | 7.8.7 | 3 | w2 | med | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.8.7.2 | Combine per-width cache prices with the joint digest law at the same live cut | 7.8.7 | 3 | w2 | med | M | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md |
| 7.8.7.2.1 | Bound cache work at each exposed prefix under the one-fill and slot invariants | 7.8.7.2 | 3 | w2 | med | M | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.7.2.1.1 | Show a menu key fills at most once in the installed capped visit even when the answer is zero | 7.8.7.2.1 | 3 | w2 | med | M | bramcohen/w2-a5-census b8f020cba SignerCacheBudget2752.md |
| 7.8.7.2.1.1.1 | Separate the zero chain charge of a hot advance before weakening | 7.8.7.2.1.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkAdvance2752.lean |
| 7.8.7.2.1.1.2 | Distinguish cold resolves from reads of an occupied slot | 7.8.7.2.1.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkResolve2752.lean |
| 7.8.7.2.1.1.3 | Bound the second half of a fill | 7.8.7.2.1.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkHalf2752.lean |
| 7.8.7.2.1.1.4 | Write a nonzero flag independently of the payload | 7.8.7.2.1.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 MenuChainSpec2752.lean |
| 7.8.7.2.1.1.5 | Preserve earlier hot slots under Retained | 7.8.7.2.1.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapChildCache2752.lean |
| 7.8.7.2.1.1.6 | Compose silent steps between menu calls | 7.8.7.2.1.1 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapMenuSilent2752.lean |
| 7.8.7.2.1.2 | Inject all pending and completed nonroot productions into the first-list slots before the first-full stop | 7.8.7.2.1 | 3 | w2 | med | M | bramcohen/w2-a5-census b8f020cba SignerCacheBudget2752.md |
| 7.8.7.2.1.2.1 | Dispatch immediately on a full first list | 7.8.7.2.1.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkFull2752.lean |
| 7.8.7.2.1.2.2 | Save the next leaf at the current ordinal | 7.8.7.2.1.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkLeafSave2752.lean |
| 7.8.7.2.1.2.3 | Account for an interior save at the current ordinal | 7.8.7.2.1.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkDeepSave2752.lean |
| 7.8.7.2.1.2.4 | Charge the root-child insert even on a rejected publication | 7.8.7.2.1.2 | 5 | w2 | med | S | bramcohen/w12-cap-walk df3dfa691 SignLogCapWalkPublish2752.lean |
| 7.8.7.2.1.3 | Count slot, cache, fixed and callback charges for widths 16, 32 and 64 | 7.8.7.2.1 | 3 | w2 | low | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.7.2.2 | Use width_law for each mark before applying the exclusion filter | 7.8.7.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Uniform2752DigestStep.lean |
| 7.8.7.2.3 | Extend the nonnegative fresh majorant to all accepted digests before taking the mean | 7.8.7.2 | 3 | w2 | med | S | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md |
| 7.8.7.2.4 | Stop the earlier coupling at the capped index or first-full exit under the fresh assignment premise | 7.8.7.2 | 3 | w2 | med | M | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.7.2.4.1 | Instantiate the assignment of physical queries to distinct fresh tape coordinates before defects | 7.8.7.2.4 | 4 | w2 | high | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.7.2.4.1.1 | Separate fixed setup and earlier visits from the searched suffix | 7.8.7.2.4.1 | 3 | w2 | med | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md |
| 7.8.7.2.4.1.2 | Identify the first and second HT tip coordinates by band and nonce | 7.8.7.2.4.1 | 3 | w2 | med | S | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md |
| 7.8.7.2.4.1.3 | Recover ring fields from packets using Ring.unique | 7.8.7.2.4.1 | 5 | w2 | low | S | main 9b5586cc3 Uniform2754CallsAddress.lean |
| 7.8.7.2.4.1.4 | Separate owner offer packets from the ring and root blocks | 7.8.7.2.4.1 | 5 | w2 | low | S | main 9b5586cc3 Uniform2754CallsUpper.lean |
| 7.8.7.2.4.1.5 | Preserve the logical cache key and endpoint through hits and later fills | 7.8.7.2.4.1 | 4 | w2 | high | M | bramcohen/w2-a5-census 0e21823da SignerActiveCache2752.md · bramcohen/astra-w20-census `ceb1764bb` AuditSignerHigh2752 |
| 7.8.7.2.4.1.5.1 | Bound cleared flags by 128 times the current owner count | 7.8.7.2.4.1.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignStoreOwnerClear.lean |
| 7.8.7.2.4.1.5.2 | Recover each supported key from its address using Key.unique | 7.8.7.2.4.1.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapMenuKey2752.lean |
| 7.8.7.2.4.1.5.3 | Locate each active flag inside the installed clear via Key.flagSlot | 7.8.7.2.4.1.5 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapMenuScope2752.lean |
| 7.8.7.2.4.1.5.4 | Initialize only the active cache by cacheAtSeek | 7.8.7.2.4.1.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapMenuScope2752.lean |
| 7.8.7.2.4.1.5.5 | Supply depth and seek data at the installed search start | 7.8.7.2.4.1.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapChildInstalledStart2752.lean |
| 7.8.7.2.4.1.5.6 | Preserve validity on retained keys when no new flag is live | 7.8.7.2.4.1.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapMenuKeep2752.lean |
| 7.8.7.2.4.1.5.7 | Extend validity and retain earlier entries by CacheOK.fill | 7.8.7.2.4.1.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapMenuKeep2752.lean |
| 7.8.7.2.4.1.5.8 | Show a silent transition supplies both keep premises | 7.8.7.2.4.1.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapMenuSilent2752.lean |
| 7.8.7.2.4.1.5.9 | Transport active keys and links under a reference state change | 7.8.7.2.4.1.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapMenuRekey2752.lean |
| 7.8.7.2.4.1.5.10 | Recover active owner j minus width from frame offset 40 | 7.8.7.2.4.1.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapChildFramesTip2752.lean |
| 7.8.7.2.4.1.5.11 | Use activity to read the live quarter payloads in halfPrefix | 7.8.7.2.4.1.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapMenuHalf2752.lean |
| 7.8.7.2.4.1.5.12 | Propagate the active bound through the unpriced menuPrefix | 7.8.7.2.4.1.5 | 5 | w2 | med | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogCapMenuComplete2752.lean |
| 7.8.7.2.4.1.6 | Distinguish unary arguments using the preceding degree at the same site | 7.8.7.2.4.1 | 3 | w2 | med | S | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md |
| 7.8.7.2.4.1.7 | Resume from slot plus 28 to enumerate exactly the next matching partner | 7.8.7.2.4.1 | 3 | w2 | med | S | main 9b5586cc3 ReaderIssueBuckets2752.md |
| 7.8.7.2.4.1.8 | Assign the unique ordered child input at each join and at every issued callback | 7.8.7.2.4.1 | 3 | w2 | med | M | bramcohen/w2-a5-census d1b8ba14b SignerFreshArrays2752.md |
| 7.8.7.2.4.2 | Invert the exchange of recorded queries and auxiliary words even at an earlier stopping decision | 7.8.7.2.4 | 3 | w2 | med | S | bramcohen/w2-a5-census 6802cdd76 SignerPriceCheck2752.md |
| 7.8.7.2.5 | Bound joint fresh and width mass with fresh_le | 7.8.7.2 | 5 | w2 | low | S | main 9b5586cc3 Uniform2752PhysSelect.lean |
| 7.8.7.2.6 | Propagate affine dependence on owner price and apply the 6/5 correction only once | 7.8.7.2 | 3 | w2 | low | S | bramcohen/w2-a5-census e3e5e8aae SignerReplayPrice2752.md |
| 7.8.8 | scans bounds the terminal mean by initial_quote | 7.8 | 5 | w2 | med | S | bramcohen/w12-cap-rate d4afffb0a SignLogCapMomentSteps2752.lean |
| 7.8.8.1 | live_bound adds the skip, shared and fresh parts with Replay and OwnerCost | 7.8.8 | 5 | w2 | low | S | bramcohen/w12-cap-rate d4afffb0a SignLogCapMomentFlow2752.lean |
| 7.8.8.2 | one_scan sums live levels with the frozen part and iterates to 2^25 | 7.8.8 | 5 | w2 | low | S | bramcohen/w12-cap-rate d4afffb0a SignLogCapMomentSteps2752.lean |
| 7.8.8.3 | Compute full_room at the signing rate r as r^395260 times r times 20324 ≤ 2^16 | 7.8.8 | 5 | w2 | low | S | bramcohen/w12-cap-rate d4afffb0a SignLogCapMomentAverage2752.lean |
| 7.8.9 | Transfer the finite table moment by AverageSign.direct | 7.8 | 5 | w2 | low | S | bramcohen/w12-cap-rate d4afffb0a SignAverageMoment.lean |
| 7.8.10 | Bound the signing component in the shared keygen experiment by signMoment_le_direct | 7.8 | 5 | w2 | low | S | bramcohen/w12-cap-rate d4afffb0a HonestDirectMoments.lean |
| 7.9 | Connect the installed interfaces to the reader and companion certificate | 7 | 3 | w2 | med | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.9.1 | retained_transfer uses the installed completeness from 7.2 | 7.9 | 5 | w2 | med | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.9.1.1 | Supply domain via scope_log with D = scope a extra | 7.9.1 | 5 | w2 | low | S | bramcohen/w2-installed-grid 06ca3c7e4 SignLogInstalledGridScope2752.lean |
| 7.9.1.2 | Supply sites via scope_request at installationSeed sk for every address | 7.9.1 | 5 | w2 | low | S | bramcohen/w2-installed-grid 06ca3c7e4 SignLogInstalledGridScope2752.lean |
| 7.9.1.3 | Supply covers via scope_honest for every secret | 7.9.1 | 5 | w2 | low | S | bramcohen/w2-installed-grid 06ca3c7e4 SignLogInstalledGridScope2752.lean |
| 7.9.1.4 | Apply retained_win and failure_floor with complete and the three table inclusions | 7.9.1 | 5 | w2 | low | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.9.2 | Construct the certificate directly from the installed fields | 7.9 | 3 | w2 | med | M | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.9.2.1 | Take admission from 7.1 and completeness from 7.2 | 7.9.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogOwnerComplete2752.lean |
| 7.9.2.2 | Combine key and sign moments under compressionBudgets_iff with signMoment_le_direct, given both models | 7.9.2 | 5 | w2 | med | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.9.2.3 | Use Verifier.LayerBudget.limits_proved at the installed images to supply cycles, ceiling and blocks | 7.9.2 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Assembly2752Limits.lean |
| 7.9.2.3.1 | Compute the installed verifier allowance of 502029 cycles | 7.9.2.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 Assembly2752Limits.lean |
| 7.9.2.3.2 | Transport the cycle ceiling and compression bound through the image switch | 7.9.2.3 | 5 | w2 | low | S | bramcohen/astra-w17-owner-rows 7861ba0a8 SignLogAdmission2752.lean |
| 7.9.2.4 | Import the parent security conclusion only for final assembly | 7.9.2 | 3 | w2 | med | S | bramcohen/w2-a5-census 246a10be9 SignerCensusEstimates2752.md |
| 7.9.2.5 | Supply termination by 7.7 with the reserve prices given the universal witness | 7.9.2 | 5 | w2 | high | S | bramcohen/w12-cap-reserve ccebffd66 SignLogCapReserveWitness2752.lean |
| 7.10 | Check release gates on a single integrated proof closure | 7 | 2 | w2 | high | M | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md |
| 7.10.1 | Check closure size within 32 MiB after pruning the oversized candidate imports | 7.10 | 2 | w2 | high | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md |
| 7.10.1.1 | Count transitive project imports once per module for the candidate completeness root | 7.10.1 | 3 | w2 | low | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md |
| 7.10.1.2 | Compare present candidate source bytes to 33554432 and count the excess | 7.10.1 | 3 | w2 | low | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md |
| 7.10.1.3 | Count 59833334 raw source bytes in 11540 present imports of SignLogOwnerComplete2752 including itself | 7.10.1 | 3 | w2 | low | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md (static import count) |
| 7.10.1.4 | Isolate 44870440 bytes in SecurityClose2752 reached through SignLogComplete2752 | 7.10.1 | 3 | w2 | low | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md (static import count) |
| 7.10.1.5 | Project two signer import cuts and compute their effect when rejoined to the security graph | 7.10.1 | 3 | w2 | med | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md |
| 7.10.1.6 | Account for generated dependencies and the full source union at integration | 7.10.1 | 2 | w2 | high | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md (final integrated closure searched, none) |
| 7.10.1.7 | Deduplicate 146 cited modules and four roots against the unchanged security graph in the projected overlay | 7.10.1 | 3 | w2 | med | S | bramcohen/w2-a5-census 14c47cd85 SignerCensusEstimates2752.md |
| 7.10.1.8 | Attribute 2276448 of the extra 3692818 evidence bytes to the six direct low table citations | 7.10.1 | 3 | w2 | low | S | bramcohen/w2-a5-census 14c47cd85 SignerCensusEstimates2752.md |
| 7.10.1.9 | Identify 64 potential shared menu and reader paths for group 3.1 before merging ledgers | 7.10.1 | 3 | w2 | med | S | bramcohen/w2-a5-census 14c47cd85 SignerCensusEstimates2752.md |
| 7.10.2 | Check the complete build within 10 hours | 7.10 | 2 | w2 | high | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md |
| 7.10.2.1 | Check elapsed time through successful completion on the integrated commit using the signer time estimate | 7.10.2 | 2 | w2 | high | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md (final run searched, none) |
| 7.10.2.2 | Compare observed incomplete run duration with 36000 seconds | 7.10.2 | 3 | w2 | low | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md |
| 7.10.2.3 | Sum 607 matching durations in the projected increment and count missing observations | 7.10.2 | 3 | w2 | low | S | bramcohen/w2-a5-census 14c47cd85 SignerCensusEstimates2752.md |
| 7.10.3 | Check every module within 24 GiB | 7.10 | 2 | w2 | high | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md |
| 7.10.3.1 | Check per-module peaks on the integrated run using the available signer RSS estimates | 7.10.3 | 2 | w2 | high | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md (final peaks searched, none) |
| 7.10.3.2 | Compare the available maximum resident set measurements with 25769803776 bytes | 7.10.3 | 3 | w2 | low | S | bramcohen/w2-a5-census 7d9904a83 SignerCensusEstimates2752.md |
| 7.10.3.3 | Check the maximum of 616 sampled peaks in the projected increment | 7.10.3 | 3 | w2 | low | S | bramcohen/w2-a5-census 14c47cd85 SignerCensusEstimates2752.md |

## 8. Payment and ring read

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 8 | Supply lastWriter, fits and hIL on the same installed visit as the population bound | 1.1 | 1 | w12 | high | L | [ActiveWriter](ActiveWriter2752.md) |
| 8.1 | Set the visit predicates and call budget of the capped trial | 8 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.1.1 | Realize the signing visit at the actual grid destination and service | 8.1 | 1 | w12 | high | M | bramcohen/astra-w21-measure `a7220268a` ReaderInstalledProducer2752 §3 |
| 8.1.1.1 | Use Common.on_cell at the underlying reference row and chosen column | 8.1.1 | 5 | w12 | low | S | [RowGate](RowGate2752.md) and ReaderMeasureDestination2752 at `db06cde4d` |
| 8.1.1.2 | Use programs = machinePrograms SignerLog.sub in the capped trial | 8.1.1 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderWriterLaunch2752 |
| 8.1.1.3 | Apply OnDraw.tree, service and labels with the grid suffix tape | 8.1.1 | 5 | w12 | low | S | [TrialScope](TrialScope2752.md) and 5.3.2.5 |
| 8.1.1.4 | Apply OnDraw.event at each index | 8.1.1 | 5 | w12 | low | S | [TrialScope](TrialScope2752.md) and 5.3.2.5 |
| 8.1.1.5 | Transport the agreed sign step at the actual grid oracle using scope_writer | 8.1.1 | 3 | w12 | low | S | [TrialScope](TrialScope2752.md) |
| 8.1.2 | Use the trial counter N = Q−6 after accounting for the padded tree | 8.1 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.1.2.1 | Apply the capped floor at successful invocations, using the same program and domain | 8.1.2 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 and §7 |
| 8.1.2.1.1 | Supply OwnerWithDecode by composing the physical front, charged walk and return for the matched payment | 8.1.2.1 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.1 | Recover ScanAt at the old state | 8.1.2.1.1 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.2 | Identify selectPhys on the indexed word | 8.1.2.1.1 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.3 | Preserve Paying to the decode entry | 8.1.2.1.1 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.4 | Track the 310 and 424 step indices to the decoded state | 8.1.2.1.1 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.5 | Identify Ring with residual counters 2^25−(i+1) and 26−(j+1) | 8.1.2.1.1 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.6 | Supply Tables at the ring state | 8.1.2.1.1 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.7 | Use physical_tight to produce the Start state | 8.1.2.1.1 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.8 | Produce the charged owner walk for all hash replies, even without a successful list | 8.1.2.1.1 | 1 | w12 | high | L | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 and LogCapOwnerMeter2752.md |
| 8.1.2.1.1.9 | Use close to turn Returned into Cut | 8.1.2.1.1 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.9.1 | Use selected_segment on SelectedReturn | 8.1.2.1.1.9 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.9.2 | On Retry identify the height link PC | 8.1.2.1.1.9 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.9.3 | Carry the stack register value 0x18d0 | 8.1.2.1.1.9 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.9.4 | Check status zero or four before retry.back and exit | 8.1.2.1.1.9 | 5 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.10 | Add 807293 + 1938936 + 0 = 2746229 | 8.1.2.1.1 | 2 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.1.1.11 | Add 32881286 + 655300207 + 84945 = 688266438 | 8.1.2.1.1 | 2 | w12 | low | S | bramcohen/w12-cap-joint `3cb018beb` SignLogCapOwnerClose2752 |
| 8.1.2.2 | Apply counted with the key generation evaluation and call floor | 8.1.2 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.1.2.3 | Bound the padded evaluation length by N | 8.1.2 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.1.2.4 | Identify the terminal history at N by Trial.terminal | 8.1.2 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.1.3 | Set X to the indicator of Keep and use x1 | 8.1 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.1.4 | Discharge hX by reflexivity | 8.1 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.1.5 | Apply fits under Keep, no Gen and no grid event | 8.1 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.1.6 | Project ILaunch to I by hIL | 8.1 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.1.7 | Identify a unique first active place by Trial.unique | 8.1 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderWriterLaunch2752 |
| 8.2 | Ordinary panel alternative with selector none — derive the active writer given installation and visits | 8 | 3 | w12 | low | S | [ActiveWriter](ActiveWriter2752.md) and [SelectedWriter](SelectedWriter2752.md) |
| 8.2.1 | Eliminate IsSign to fix the message, continuation, history and release | 8.2 | 3 | w12 | low | S | [ActiveWriter](ActiveWriter2752.md) |
| 8.2.2 | Apply Active there to recover the actual output and kept proof | 8.2 | 3 | w12 | low | S | [ActiveWriter](ActiveWriter2752.md) |
| 8.2.3 | For the ordinary panel construct InstalledAt given Match, point, top and live | 8.2 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.3.1 | Apply trialPoint for height 197 on the installed trial | 8.2.3 | 5 | w12 | low | S | ReaderInstalledTrial2752 at `0254befc1` |
| 8.2.3.2 | Apply trialPoint for token 75723 on the installed trial | 8.2.3 | 5 | w12 | low | S | ReaderInstalledTrial2752 at `0254befc1` |
| 8.2.3.3 | Apply activeTop to scanAt on the active successful sign branch | 8.2.3 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledRunGrid2752 |
| 8.2.3.4 | Apply topAgreement.returned at the same message to obtain tree and boot | 8.2.3 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.3.5 | live supplies a witness for every kept place | 8.2.3 | 1 | w12 | med | M | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 and bramcohen/astra-w21-measure `a7220268a` ReaderInstalledProducer2752 |
| 8.2.3.6 | Apply Match.cells under selector none and the counter bound | 8.2.3 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.4 | Under selector none apply Match.panel for the matched message service | 8.2 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.4.1 | Choose d and prove room for 2^25 indices | 8.2.4 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.4.2 | Identify starts r on the physical line | 8.2.4 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.4.3 | Construct H at every salt and message | 8.2.4 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.4.4 | Prove the line formula with baseOf and the counter | 8.2.4 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.4.5 | Identify sign after recording the opening history | 8.2.4 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.4.6 | Identify the panel with TicketRow.panel using the same table and base | 8.2.4 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.2.5 | Use outputOfCatalog to produce OutputRows | 8.2 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderInstalledCatalog2752 |
| 8.2.5.1 | Use the same InstalledAt as 8.2.3 | 8.2.5 | 1 | w12 | high | M | bramcohen/astra-w21-measure `a7220268a` ReaderInstalledCatalog2752 |
| 8.2.5.2 | Take the top root scan equality from that installation | 8.2.5 | 1 | w12 | high | M | bramcohen/astra-w21-measure `a7220268a` ReaderInstalledCatalog2752 |
| 8.2.5.3 | Supply Genuine for the seed labels | 8.2.5 | 1 | w12 | high | M | bramcohen/astra-w21-measure `a7220268a` ReaderInstalledCatalog2752 |
| 8.2.5.4 | Supply Placed for every retained payment on the same catalog | 8.2.5 | 1 | w12 | high | M | bramcohen/astra-w21-measure `a7220268a` ReaderInstalledCatalog2752 |
| 8.2.5.4.1 | Obtain a defined catalog lookup at the payment place and ticket | 8.2.5.4 | 1 | w12 | high | M | bramcohen/astra-w21-measure `a7220268a` ReaderInstalledCatalog2752 and 4.5 |
| 8.2.5.4.2 | Identify the exposed numeric fields with the retained record using 8.3 | 8.2.5.4 | 1 | w12 | high | M | ReaderLookupSupport2752 at `fac7cb1e4` and 4.5 |
| 8.2.5.4.2.1 | Identify ordinary sibling comparisons via earlier Source | 8.2.5.4.2 | 4 | w12 | low | S | [ReadPathFields](ReadPathFields2752.md) · reviewed by astra-w21 |
| 8.2.5.4.2.2 | Transport ordinary siblings to the retained observation | 8.2.5.4.2 | 4 | w12 | low | S | [ReadPathFields](ReadPathFields2752.md) · reviewed by astra-w21 |
| 8.2.5.4.2.3 | Identify HT3 tip inputs at the observed state | 8.2.5.4.2 | 4 | w12 | low | S | [ReadPathFields](ReadPathFields2752.md) · reviewed by astra-w21 |
| 8.2.5.4.3 | Prove AlignedUpper at every lower layer with the recorded first state | 8.2.5.4 | 1 | w12 | high | M | bramcohen/astra-w21-measure `a7220268a` ReaderInstalledCatalog2752 and 4.5 |
| 8.2.6 | Apply fieldsOfOutput with the current output and kept proof | 8.2 | 5 | w12 | low | S | bramcohen/astra-w21-measure `a7220268a` ReaderInstalledOutput2752 |
| 8.2.7 | Apply preparedB to the same installation and field service | 8.2 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.7.1 | Obtain arrival and initial banked scan from boot.arrivedBank | 8.2.7 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.7.2 | Identify all indexed hash words | 8.2.7 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.7.3 | Use InstalledAt.cells on the first 2^25 indices | 8.2.7 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.7.4 | Use InstalledAt.kept at every retained place | 8.2.7 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.7.5 | Produce PaymentsB at every reached physical selection | 8.2.7 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.7.5.1 | Apply paidSplit with the banked input | 8.2.7.5 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.7.5.1.1 | Obtain the physical launch from TopBank by physicalLaunchGoal | 8.2.7.5.1 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2 | Apply launchSplit to the arrival on the same execution | 8.2.7.5.1 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2.1 | Use chain to distinguish a caller zero from a RingCut | 8.2.7.5.1.2 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2.2 | Project arrival, Back, status, bank size and failure from Zero.facts | 8.2.7.5.1.2 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2.3 | Apply ringSplit to the RingCut | 8.2.7.5.1.2 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2.3.1 | Extract the incoming prefix and nextReady from RingCut.facts | 8.2.7.5.1.2.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2.3.2 | Use the same first seek for Front and OrdinaryRows as in 8.3.2 | 8.2.7.5.1.2.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2.3.3 | Apply Front.receipts to those exact witnesses | 8.2.7.5.1.2.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2.3.4 | On selection retain both prefixes and the selected witness | 8.2.7.5.1.2.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2.3.5 | On failure use zeroCaller to recover the owner row | 8.2.7.5.1.2.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.2.3.6 | Transport ring_frame through frameAtReturn and retain the bank bound | 8.2.7.5.1.2.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.3 | Use launchVisit and compose_eval to identify failedStage on the failure arm | 8.2.7.5.1 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.1.4 | Keep the original offer state and terminal state on the success arm | 8.2.7.5.1 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSplit2752 |
| 8.2.7.5.2 | On failure provide the Back witness, zero return and stage failure | 8.2.7.5 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.7.5.3 | On success retain the actual ReturnedOffer and its arrival | 8.2.7.5 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.7.5.4 | Apply FieldsAtReturn to the observed tail and retained place | 8.2.7.5 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentPanel2752 |
| 8.2.8 | Apply replyB with physicalBootGoal and use sign_step to exclude Diff | 8.2 | 3 | w12 | low | S | [ActiveWriter](ActiveWriter2752.md) |
| 8.3 | Read the ordinary ring fields from the preserved first seek | 8 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752 |
| 8.3.1 | Obtain Launch and nextReady on the physical path | 8.3 | 3 | w12 | med | M | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentSearch2752.md |
| 8.3.2 | Apply firstSeeksWithRows to get Front and OrdinaryRows at the same first state | 8.3 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingReadSeek2752 |
| 8.3.2.1 | Use firstSeeksLogged to keep the stamped descent | 8.3.2 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingReadSeek2752 |
| 8.3.2.2 | Extract the same Front for the read and the loop | 8.3.2 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingReadSeek2752 |
| 8.3.2.3 | Apply RowRead.fromLog before forgetting the saved writes | 8.3.2 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingReadSeek2752 |
| 8.3.2.3.1 | Read active and opposite column indices modulo 2049 | 8.3.2.3 | 3 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752.md |
| 8.3.2.3.2 | Use the selected serial tag to identify each saved triple | 8.3.2.3 | 3 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752.md |
| 8.3.2.3.3 | Exclude overwrites by other serial steps and columns | 8.3.2.3 | 3 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752.md |
| 8.3.2.3.4 | Complete the active guard and opposite label at row 45 | 8.3.2.3 | 3 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752.md |
| 8.3.2.3.5 | Transport the ordered children through the parent equation | 8.3.2.3 | 3 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752.md |
| 8.3.2.3.6 | Descend to the row 2 pair | 8.3.2.3 | 3 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752.md |
| 8.3.2.3.7 | Preserve the pair through copy, clear and seek frames | 8.3.2.3 | 3 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752.md |
| 8.3.3 | Keep OrdinaryRows and the receipt budget through owner progress | 8.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentInduct2752 |
| 8.3.3.1 | Use Front at the exact seek endpoints | 8.3.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentInduct2752 |
| 8.3.3.2 | Supply OrdinaryRows at the same first state | 8.3.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentInduct2752 |
| 8.3.3.3 | Supply Launch from the selected execution | 8.3.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentInduct2752 |
| 8.3.3.4 | Supply nextReady at ht0 | 8.3.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentInduct2752 |
| 8.3.3.5 | Supply nextBank at ht0 | 8.3.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentInduct2752 |
| 8.3.3.6 | Use pairedReceipts with 666311421 and CYCLE_LIMIT minus 33688580 | 8.3.3 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentInduct2752 |
| 8.3.4 | Specialize OrdinaryRows.read to this retained offer | 8.3 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752 |
| 8.3.4.1 | Identify the two ordered children with the copied pair in descend | 8.3.4 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752 |
| 8.3.4.2 | Read the two low degrees | 8.3.4 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752 |
| 8.3.4.3 | Read the row seed equal to the owner index | 8.3.4 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752 |
| 8.3.4.4 | Read the header as 256 times the position plus 231 | 8.3.4 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752 |
| 8.3.4.5 | Recover the route byte at 0x1444 | 8.3.4 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752 |
| 8.3.4.6 | Recover the route byte at 0x144c | 8.3.4 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752 |
| 8.3.5 | Pass the two zero upper nonce words by Held.rowNonce | 8.3 | 5 | w12 | low | S | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752 |
| 8.3.6 | Supply the two shallow marks and the low nonce from the same menu witness | 8.3 | 1 | w12 | high | M | bramcohen/w12-ring-rows `c3cdfcf8e` SignLogRingRead2752.md and section 2 |
| 8.4 | Keep owner progress and the caller exit on one finite retained trace | 8 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.4.1 | Supply ScanAt at the indexed input | 8.4 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.4.2 | Carry the arrival to the final state | 8.4 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.4.3 | Require the actual halt | 8.4 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.4.4 | Supply the four transitions of the owner walk | 8.4 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.4.4.1 | Initialize J at the first owner state | 8.4.4 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.4.4.2 | Show each seek is a positive segment ending at CallerExit or O | 8.4.4 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.4.4.3 | At O prove Ready and OwnerFrame with the owner caller link | 8.4.4 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.4.4.4 | After a resuming callback restore J at its actual endpoint | 8.4.4 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.4.5 | Split the result into owner failure with zero register or Chosen with arrival | 8.4 | 5 | w12 | low | S | bramcohen/w12-r9a-exclusion `608184ede` R9aPaymentOwner2752 |
| 8.5 | Derive the selected writer on the full draw given advance | 8 | 4 | w12 | low | S | [SelectedWriter](SelectedWriter2752.md) · reviewed by astra-w22 |
| 8.5.1 | Extract the active signed result and kept place | 8.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledRunGrid2752 |
| 8.5.2 | Exclude outerMiss by its incompatible halt | 8.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledRunGrid2752 |
| 8.5.3 | Recover the scan pair from the successful branch of scanAt | 8.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledRunGrid2752 |
| 8.5.4 | Assemble runMatch from the same bank and message coverage | 8.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledRunGrid2752 |
| 8.5.5 | Use Match.prior on the same active node | 8.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledRunGrid2752 |
| 8.5.5.1 | Split PriorNode by selector | 8.5.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.5.5.2 | In the absent branch use activeRows with priorOfRows | 8.5.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.5.5.3 | In the selected branch specialize SelectedAt to the current output | 8.5.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.5.5.4 | Identify the service digest by message_eq | 8.5.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.5.5.5 | Rewrite the selected salt and packed response and apply sign_step | 8.5.5 | 5 | w12 | low | S | bramcohen/astra-w22-nonce `0254befc1` ReaderInstalledPanel2752 and ReaderInstalledEvidence2752 |
| 8.5.6 | Specialize returnPrior under ReturnAgreement on the original installed rows | 8.5 | 5 | w12 | low | S | 5.6.1 and Uniform2752NonceReturnPrior at `0254befc1` |
| 8.5.7 | Specialize matchedPrior to the installed carrier given the two agreements and construction | 8.5 | 4 | w12 | low | S | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |
| 8.5.7.1 | Form the return source before installing the selector | 8.5.7 | 4 | w12 | low | S | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |
| 8.5.7.2 | Commute installation with the scan pair update | 8.5.7 | 4 | w12 | low | S | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |
| 8.5.7.3 | Keep seed vectors and dependent reads fixed through the cache updates | 8.5.7 | 4 | w12 | low | S | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |
| 8.5.7.4 | Preserve the compiled menu before setting the service payload | 8.5.7 | 4 | w12 | low | S | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |
| 8.5.7.5 | Use indexAt on the installed run to recover the actual signing record | 8.5.7 | 4 | w12 | low | S | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |
| 8.5.7.6 | Apply fitted with the successful scan and unchanged salt | 8.5.7 | 4 | w12 | low | S | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |
| 8.5.7.7 | Use prior with the agreements at this source | 8.5.7 | 4 | w12 | low | S | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |
| 8.5.7.8 | Transport the two agreement propositions along joint tuple equality | 8.5.7 | 4 | w12 | low | S | [MatchedPrior](MatchedPrior2752.md) · reviewed by astra-w22 |

## 9. Comparisons between trials

| id | statement | consumed by | stage | owner | risk | size | evidence |
|---|---|---|---:|---|---|---|---|
| 9 | Justify the coupled upper service and its comparisons across trials | 1.1 | 1 | astra-w23 | high | L | [ReaderGrid2752](../../src/ReaderGrid2752.lean) |
| 9.1 | Cross-secret upper gate at fixed usable exterior | 9 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and [CommonGate](CommonGate2752.md) · reviewed by astra-w21 |
| 9.1.1 | Fix one usable exterior ω and a single Deep record Δω ω before choosing either key half | 9.1 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and [CommonGate](CommonGate2752.md) · reviewed by astra-w21 |
| 9.1.1.1 | Fix the exterior data determining the common rule without projecting a key | 9.1.1 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.1.1.2 | Show the usable subtype supplies all exterior side conditions simultaneously | 9.1.1 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 and [ReaderGrid2752](../../src/ReaderGrid2752.lean) |
| 9.1.2 | Separate column-dependent secret, free completion and genuine answers from the common Deep record | 9.1 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and [CommonGate](CommonGate2752.md) · reviewed by astra-w21 |
| 9.1.2.1 | Use Common.cell_key for the left column | 9.1.2 | 5 | astra-w23 | med | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 |
| 9.1.2.2 | Use Common.cell_key for the right column | 9.1.2 | 5 | astra-w23 | med | M | bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 |
| 9.1.2.3 | Compute each free set with its own secret and Gen predicate | 9.1.2 | 5 | astra-w23 | med | M | bramcohen/astra-w21-measure `54313f539` ReaderMeasurePhysical2752 |
| 9.1.2.4 | Apply Site.install separately to each completion | 9.1.2 | 5 | astra-w23 | med | M | bramcohen/astra-w21-measure `54313f539` ReaderMeasurePhysical2752 |
| 9.1.3 | Prove hΔ by record equality on all arguments, including histories on Gen events | 9.1 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.1.3.1 | Identify Deep.siteOK with the exterior field for every row and site | 9.1.3 | 4 | astra-w23 | med | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.1.3.2 | Identify Deep.avail with the exterior field for every history and location | 9.1.3 | 4 | astra-w23 | med | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.1.3.3 | Identify Deep.U with the exterior field for every location | 9.1.3 | 4 | astra-w23 | med | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.1.3.4 | Identify Deep.D with the exterior field for every location and label | 9.1.3 | 4 | astra-w23 | med | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.1.3.5 | Identify Deep.bg with the exterior field for every query | 9.1.3 | 4 | astra-w23 | med | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.1.3.6 | Identify Deep.other with the exterior field for every history, query and view via 9.2.2 | 9.1.3 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.1.3.7 | Identify Deep.grant with the exterior field for every history, message and coordinate | 9.1.3 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.1.3.8 | Identify Deep.sign with the exterior field for every history, message and view | 9.1.3 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and bramcohen/astra-w21-measure `db06cde4d` ReaderMeasureMean2752 · reviewed by astra-w21 |
| 9.2 | Cross-key comparison at the same public observation | 9 | 1 | astra-w23 | high | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) and [Uniform2752CoupledGate](../../src/Uniform2752CoupledGate.lean) |
| 9.2.1 | Compare the two Builder outputs on the required projection | 9.2 | 1 | astra-w22 | high | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) and [Uniform2752CoupledGate](../../src/Uniform2752CoupledGate.lean) |
| 9.2.2 | Identify gateOther extensionally at every history, query and view, even off the execution path | 9.2 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and [CommonGate](CommonGate2752.md) · reviewed by astra-w21 |
| 9.2.2.1 | Compare the default answer some (bg q) at gateAt = none | 9.2.2 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.2.2 | Compare both ring family answers at one query across the grid | 9.2.2 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.2.3 | Compare both middle family answers at one query across the grid | 9.2.2 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.2.4 | Compare both recurrence family answers at one query across the grid | 9.2.2 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.2.5 | Compare both upper answers at one query across the grid | 9.2.2 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.2.5.1 | On a chain with uavail false the answer is none by direct reduction of UData.ans in both records under the stated tests | 9.2.2.5 | 3 | astra-w23 | low | S | [CommonGate](CommonGate2752.md) |
| 9.2.2.5.2 | On an available nonphysical chain the answer is none by direct reduction of UData.ans in both records under the stated tests | 9.2.2.5 | 3 | astra-w23 | low | S | [CommonGate](CommonGate2752.md) |
| 9.2.2.5.3 | On an available physical chain compare some (W q) | 9.2.2.5 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.2.5.4 | On a nonchain with fixedP false the answer is none by direct reduction of UData.ans in both records under the stated tests | 9.2.2.5 | 3 | astra-w23 | low | S | [CommonGate](CommonGate2752.md) |
| 9.2.2.5.5 | On a nonchain with fixedP true compare some (W q) | 9.2.2.5 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.2.5.6 | Check the chain, availability and prescription tests agree or give the same result | 9.2.2.5 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.2.6 | Transport dispatch through same_families before introducing the dependent cell | 9.2.2 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.3 | Compare the prescribed upper words at the same query across the two installed tables | 9.2 | 4 | astra-w23 | high | M | [RowGate](RowGate2752.md) and [CommonGate](CommonGate2752.md) · reviewed by astra-w21 |
| 9.2.3.1 | Apply TableWord on the left at the chosen prescribed gate cell | 9.2.3 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.3.2 | Apply TableWord on the right at the same prescribed gate cell | 9.2.3 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.2.3.3 | Rewrite both answers to the word of the common family | 9.2.3 | 3 | astra-w23 | high | M | [CommonGate](CommonGate2752.md) |
| 9.3 | Compare the paid projections of two returned receipts with one issued ticket | 9 | 3 | astra-w23 | high | M | [TicketPaths](TicketPaths2752.md) |
| 9.3.1 | Recover PaidOrder at each receipt using its own offer, message and startup | 9.3 | 3 | astra-w23 | high | M | [TicketPaths](TicketPaths2752.md) |
| 9.3.1.1 | Apply ReturnedOffer.paidOrder to the left returned offer | 9.3.1 | 5 | astra-w23 | low | S | bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §52 and ReaderInstalledOfferOrder2752 |
| 9.3.1.2 | Apply ReturnedOffer.paidOrder to the right returned offer | 9.3.1 | 5 | astra-w23 | low | S | bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §52 and ReaderInstalledOfferOrder2752 |
| 9.3.2 | Identify the row used by both orders while keeping their existential order witnesses separate | 9.3 | 3 | astra-w23 | high | M | [TicketPaths](TicketPaths2752.md) and 5.7.4.11 |
| 9.3.3 | Relate the chosen and sibling pointers at every height given top pairing and child closure | 9.3 | 3 | astra-w23 | low | S | [TicketPaths](TicketPaths2752.md) |
| 9.3.3.1 | Rewrite both top observations to the register pairs | 9.3.3 | 3 | astra-w23 | low | S | [TicketPaths](TicketPaths2752.md) |
| 9.3.3.2 | Induct on the distance to the top, using the chosen pair one level higher | 9.3.3 | 3 | astra-w23 | low | S | [TicketPaths](TicketPaths2752.md) |
| 9.3.3.3 | Transport child closure to the next two observations via observed_next | 9.3.3 | 3 | astra-w23 | low | S | [TicketPaths](TicketPaths2752.md) |
| 9.3.3.4 | Split once on the common bit and permute both pairs in the same order | 9.3.3 | 3 | astra-w23 | low | S | [TicketPaths](TicketPaths2752.md) |
| 9.3.4 | Supply the actual top pairing and child closure for the physical reading comparison | 9.3 | 1 | astra-w23 | high | M | [TicketPaths](TicketPaths2752.md) and 2.3.5, 5.7.4 |
| 9.4 | Cross-digest comparison | 9 | 1 | astra-w23 | high | M | [ReaderUpperRecovery](ReaderUpperRecovery2752.md) |
| 9.4.1 | Separate the local digest profile, place and selected upper path from the common ticket coordinates | 9.4 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §52 and ReaderInstalledOfferOrder2752 |
| 9.4.2 | Restrict the comparison to callback inputs at a shared place and transport only the retained operands | 9.4 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §53 and ReaderInstalledOfferOrder2752 |
| 9.4.2.1 | selectedAcross identifies the result pair given equal places, four selected traces and SameCells | 9.4.2 | 5 | astra-w23 | low | S | bramcohen/astra-w21-measure `54313f539` ReaderInstalledSelectedResult2752 |
| 9.4.2.1.1 | Identify the paid places used by the two paths | 9.4.2.1 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledSelectedResult2752 and bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §53 and ReaderInstalledOfferOrder2752 |
| 9.4.2.1.2 | Supply bx on the left base path | 9.4.2.1 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledSelectedResult2752 and bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §53 and ReaderInstalledOfferOrder2752 |
| 9.4.2.1.3 | Supply cx on the left chosen path with the left query list | 9.4.2.1 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledSelectedResult2752 and bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §53 and ReaderInstalledOfferOrder2752 |
| 9.4.2.1.4 | Supply by′ on the right base path | 9.4.2.1 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledSelectedResult2752 and bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §53 and ReaderInstalledOfferOrder2752 |
| 9.4.2.1.5 | Supply cy on the right chosen path with the right query list and common pair data | 9.4.2.1 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledSelectedResult2752 and bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §53 and ReaderInstalledOfferOrder2752 |
| 9.4.2.1.6 | Supply link on the chosen paths | 9.4.2.1 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledSelectedResult2752 and bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §53 and ReaderInstalledOfferOrder2752 |
| 9.4.2.1.7 | Supply lo on the chosen paths | 9.4.2.1 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledSelectedResult2752 and bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §53 and ReaderInstalledOfferOrder2752 |
| 9.4.2.1.8 | Supply hi on the chosen paths | 9.4.2.1 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `54313f539` ReaderInstalledSelectedResult2752 and bramcohen/astra-w21-measure `54313f539` ReaderInstalledProducer2752 §53 and ReaderInstalledOfferOrder2752 |
| 9.4.3 | Compare controls given two one-sided replays to the same installed model suffix | 9.4 | 3 | astra-w23 | high | M | [MixedControl](MixedControl2752.md) and ReaderPhysicalPreview2752 at bramcohen/astra-w19-supplier `2198dedaa` §§2.1.6.8, 2.4.3 of the census |
| 9.4.3.1 | Fix the common model seek and startup bank given eligibility and equal upper carry | 9.4.3 | 3 | astra-w23 | high | M | [MixedControl](MixedControl2752.md) and ReaderPhysicalPreview2752 at bramcohen/astra-w19-supplier `2198dedaa` §§2.1.6.8, 2.4.3 of the census |
| 9.4.3.2 | Preview each cold tip on the reference hash before mixed replay | 9.4.3 | 3 | astra-w23 | high | M | [MixedControl](MixedControl2752.md) and ReaderPhysicalPreview2752 at bramcohen/astra-w19-supplier `2198dedaa` §§2.1.6.8, 2.4.3 of the census |
| 9.4.3.3 | Retain all live slots from a left tip on the left success including discarded probes | 9.4.3 | 3 | astra-w23 | high | M | [MixedControl](MixedControl2752.md) and ReaderPhysicalPreview2752 at bramcohen/astra-w19-supplier `2198dedaa` §§2.1.6.8, 2.4.3 of the census |
| 9.4.3.4 | Retain all live slots from a right tip on the right success including discarded probes | 9.4.3 | 3 | astra-w23 | high | M | [MixedControl](MixedControl2752.md) and ReaderPhysicalPreview2752 at bramcohen/astra-w19-supplier `2198dedaa` §§2.1.6.8, 2.4.3 of the census |
| 9.4.3.5 | Compare each projected label separately to the common installed vector at the demanded rank | 9.4.3 | 3 | astra-w23 | high | M | [MixedControl](MixedControl2752.md) and ReaderPhysicalPreview2752 at bramcohen/astra-w19-supplier `2198dedaa` §§2.1.6.8, 2.4.3 of the census |
| 9.4.3.6 | Apply typedUnique on the two model suffixes and controlOfReturn with the original realizations | 9.4.3 | 3 | astra-w23 | high | M | [MixedControl](MixedControl2752.md) and ReaderPhysicalPreview2752 at bramcohen/astra-w19-supplier `2198dedaa` §§2.1.6.8, 2.4.3 of the census |
| 9.4.3.7 | Given traces on distinct model oracles use typedOnCommon only with full word agreement on their intersection | 9.4.3 | 3 | astra-w23 | low | S | [MixedControl](MixedControl2752.md) |
| 9.4.3.8 | Derive both Returns given the paired callback books and mixed transitions in 2.1.6.8 and 2.4.3 | 9.4.3 | 3 | astra-w23 | high | L | ReaderPhysicalPreview2752 at bramcohen/astra-w19-supplier `2198dedaa` and 2.1.6.8.3 |
| 9.4.4 | ShotTransfer uses one receipt digest and one place for both normalized FirstTrial inputs by inspection of its type | 9.4 | 2 | astra-w23 | low | S | bramcohen/astra-w22-nonce `cbc5f1334` Uniform2752NonceReturnSupplier |
| 9.5 | Cross-trial menu probe | 9 | 1 | astra-w21 | high | M | bramcohen/astra-w23-menu `fea73fa26` PhysicalMenu2752 |
| 9.5.1 | Fix every other coordinate before changing one selected zero | 9.5 | 5 | astra-w21 | high | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuPrefix2752.menu_prefix |
| 9.5.2 | Derive stable partial requests from PublicRun replay laws with one hidden coordinate | 9.5 | 5 | astra-w21 | high | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuPrefix2752.stable_run |
| 9.5.2.1 | Instantiate the public replay laws on the installed menu and use MData.ans_replay on skipped inputs | 9.5.2 | 1 | astra-w21 | med | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuScan2752 |
| 9.5.2.2 | Use partial_eM to bound the middle grid sum from weighted cover and charge | 9.5.2 | 5 | astra-w21 | med | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuGrid2752.partial_eM |
| 9.5.2.2.1 | Choose the finite context type C and finite domain D c with decidable equality | 9.5.2.2 | 1 | astra-w21 | med | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuGrid2752 and ReaderMenuMarginal2752 and bramcohen/astra-w21-measure `ec6fcb778` ReaderMiddleProbe2752 |
| 9.5.2.2.1.1 | At an inactive point use an empty domain for partial_eM or a Unit dummy with total mass one for request_eM | 9.5.2.2.1 | 3 | astra-w23 | low | S | bramcohen/astra-w21-measure `ec6fcb778` ReaderMiddleProbe2752 §3 |
| 9.5.2.2.2 | Fix the exclusion sets E c j and the request r c | 9.5.2.2 | 1 | astra-w21 | med | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuGrid2752 and ReaderMenuMarginal2752 and bramcohen/astra-w21-measure `ec6fcb778` ReaderMiddleProbe2752 |
| 9.5.2.2.3 | Give nonnegative scale c from the context marginal | 9.5.2.2 | 1 | astra-w21 | med | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuGrid2752 and ReaderMenuMarginal2752 and bramcohen/astra-w21-measure `ec6fcb778` ReaderMiddleProbe2752 |
| 9.5.2.2.4 | Use 4.4.4.2.1 for the bounds 4 and 24 on examined indices | 9.5.2.2 | 3 | astra-w21 | med | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuGrid2752 and ReaderMenuMarginal2752 and bramcohen/astra-w21-measure `ec6fcb778` ReaderMiddleProbe2752 |
| 9.5.2.2.5 | Apply Request.transport given adjacent-label replay at the selected index | 9.5.2.2 | 3 | astra-w21 | med | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuGrid2752 and ReaderMenuMarginal2752 and bramcohen/astra-w21-measure `ec6fcb778` ReaderMiddleProbe2752 |
| 9.5.2.2.5.1 | Prove adjacent-label replay at a fixed lift, or uniqueness of the projected probe over supported lifts | 9.5.2.2.5 | 1 | astra-w23 | high | M | bramcohen/astra-w21-measure `ec6fcb778` ReaderMiddleProbe2752 §3 and 4.4.4 |
| 9.5.2.2.6 | Derive cover by the marginal identity for the hit indicator and nonnegative scales | 9.5.2.2 | 3 | astra-w21 | med | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuGrid2752 and ReaderMenuMarginal2752 and bramcohen/astra-w21-measure `ec6fcb778` ReaderMiddleProbe2752 |
| 9.5.2.2.7 | Derive charge by the marginal identity for the live kind and nonnegative scales | 9.5.2.2 | 3 | astra-w21 | med | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuGrid2752 and ReaderMenuMarginal2752 and bramcohen/astra-w21-measure `ec6fcb778` ReaderMiddleProbe2752 |
| 9.5.3 | Identify readerGamma with Probe.ceiling by definitional equality in partial_eM | 9.5 | 5 | astra-w21 | low | M | bramcohen/astra-w23-menu `fea73fa26` ReaderMenuGrid2752.partial_eM |
| 9.6 | Physical upper gate in one trial | 9 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) §3 |
| 9.6.1 | Choose UData.cells, the finite upper family | 9.6 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) §3 |
| 9.6.2 | Identify the chain predicate | 9.6 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) §3 |
| 9.6.3 | Identify fixedP for a nonchain cell | 9.6 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) §3 |
| 9.6.4 | Specify the physical predicate on chains | 9.6 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) §3 |
| 9.6.5 | Read the installed word W | 9.6 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) §3 |
| 9.6.6 | Identify the history test uavail | 9.6 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) §3 |
| 9.6.7 | Define the live operand liveOp | 9.6 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) §3 |
| 9.6.8 | Identify the matching label liveLab | 9.6 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) §3 |
| 9.7 | Join the two-trial comparisons with the gate record | 9 | 1 | astra-w23 | med | M | [CommonGate](CommonGate2752.md) and [ReaderPlace2752](../../src/ReaderPlace2752.lean) |
| 9.7.1 | Verify PhysLive on physical chains | 9.7 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 9.7.2 | Prove UpShape for every upper query | 9.7 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 9.7.3 | Identify prescribed upper words with the installed T via Place and TableWord | 9.7 | 3 | astra-w23 | med | M | [ReaderPhysicalPlaces](ReaderPhysicalPlaces2752.md) and bramcohen/astra-w21-measure `54313f539` ReaderMeasureGate2752 |
| 9.7.4 | Use the placed grid projections hΔ and hk at each pair in the usable subtype | 9.7 | 5 | astra-w23 | med | M | bramcohen/astra-w21-measure `54313f539` ReaderMeasureGrid2752 and [ReaderPopulation2752](../../src/ReaderPopulation2752.lean) |
| 9.7.4.1 | Use hΔ at the exact usable subtype in the population theorem | 9.7.4 | 5 | astra-w23 | med | M | bramcohen/astra-w21-measure `54313f539` ReaderMeasureGrid2752 and [ReaderPopulation2752](../../src/ReaderPopulation2752.lean) |
| 9.7.4.2 | Use hk at that same pair without a Gen side condition | 9.7.4 | 5 | astra-w23 | med | M | bramcohen/astra-w21-measure `54313f539` ReaderMeasureGrid2752 and [ReaderPopulation2752](../../src/ReaderPopulation2752.lean) |

## 10. Source size

| id | statement | consumed by | stage | owner | risk | size | evidence | budget | measured | verdict |
|---|---|---|---:|---|---|---|---|---|---|---|
| 10 | Make the final merged source closure strictly smaller than 33,554,432 bytes | 0 | 1 | astra-w23 | low | L | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | 27,852 KiB | 53,042,366 B · S | serious |
| 10.1 | Identify the contest closure | 10 | 2 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [BundlePlan](BundlePlan2752.md) | included in 10.7 | 8,695 modules · S | redo |
| 10.1.1 | Freeze the submitted root and complete import map | 10.1 | 2 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [BundlePlan](BundlePlan2752.md) | included in 10.7 | 2 roots, 18,084 edges · S | redo |
| 10.1.2 | Include all private dependencies and generated Lean under their deployed names | 10.1 | 2 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [BundlePlan](BundlePlan2752.md) | included in 10.7 | 56 private modules, 653,116 B · S | redo |
| 10.1.3 | Exclude comparison-only probes and check no excluded original shadows a replacement | 10.1 | 2 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [BundlePlan](BundlePlan2752.md) | included in 10.7 | 0 redirected originals reachable · S | redo |
| 10.2 | Reproduce the raw source count | 10 | 2 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` ShrinkExcluded2752.py | 27,852 KiB | 53,042,366 B · S | serious |
| 10.2.1 | Count every reachable local module once in bytes | 10.2 | 2 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 · [BundlePlan](BundlePlan2752.md) | included in 10.7 | 53,042,366 B · S | redo |
| 10.2.2 | Charge changed import lengths and shared decoders once | 10.2 | 2 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 · [BundlePlan](BundlePlan2752.md) | included in 10.7 | +80 B on 998 redirects · S | redo |
| 10.2.3 | Compare against the contest size rule on the final tree | 10.2 | 2 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) · [BundlePlan](BundlePlan2752.md) | included in 10.7 | 19,487,934 B excess · S | serious |
| 10.3 | Reduce the dependency graph | 10 | 1 | astra-w23 | med | M | bramcohen/astra-w23-import-trim `01cc57c08` | included in 10.7 | not measured | redo |
| 10.3.1 | Apply the two-root import changes only after validation | 10.3 | 5 | astra-w23 | med | M | bramcohen/astra-w23-import-trim `01cc57c08` | included in 10.7 | not measured | redo |
| 10.3.1.1 | Verify the committed direct imports on the chosen roots | 10.3.1 | 1 | astra-w23 | low | S | bramcohen/astra-w23-import-trim `01cc57c08` · [measurement method](#resource-checks) | included in 10.7 | not measured | redo |
| 10.3.2 | Remove the unused aligned pages through scalar store assembly | 10.3 | 5 | astra-w23 | med | M | bramcohen/astra-w23-product `a647c8cea` | included in 10.7 | not measured | redo |
| 10.3.2.1 | Check the three formulas at empty aligned set in quotes_empty | 10.3.2 | 5 | astra-w23 | low | S | bramcohen/astra-w23-product `a647c8cea` | included in 10.7 | not measured | redo |
| 10.3.3 | Recalculate overlap with earlier source savings | 10.3 | 1 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` ShrinkExcluded2752.py | included in 10.7 | not measured | redo |
| 10.4 | Reduce numerical source | 10 | 1 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 | included in 10.7 | not measured | redo |
| 10.4.1 | Validate the F2, scale and shared bank replacements | 10.4 | 5 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 | included in 10.7 | not measured | redo |
| 10.4.1.1 | Compare the generated bank outputs with all original statements | 10.4.1 | 1 | astra-w23 | low | S | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 · [measurement method](#resource-checks) | included in 10.7 | not measured | redo |
| 10.4.2 | Validate low width and high sheet replacements | 10.4 | 5 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 | included in 10.7 | not measured | redo |
| 10.4.2.1 | Emit all width replacements and verify the redirects | 10.4.2 | 1 | astra-w23 | low | S | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 · [measurement method](#resource-checks) | included in 10.7 | not measured | redo |
| 10.4.3 | Validate the retained ledger and grid representations | 10.4 | 5 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 | included in 10.7 | not measured | redo |
| 10.4.3.1 | Certify equality of the reconstructed lists on every index | 10.4.3 | 1 | astra-w23 | low | S | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 · [measurement method](#resource-checks) | included in 10.7 | not measured | redo |
| 10.4.4 | Validate the remaining private literal pilots | 10.4 | 5 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 | included in 10.7 | not measured | redo |
| 10.4.4.1 | Record each pending kernel result and withdraw failed variants | 10.4.4 | 1 | astra-w23 | low | S | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 · [measurement method](#resource-checks) | included in 10.7 | not measured | redo |
| 10.4.5 | Reduce tracked source by the remaining measured deficit | 10.4 | 2 | astra-w23 | med | M | bramcohen/astra-w23-shrink `315d20a4c` Shrink2752 · [BundlePlan](BundlePlan2752.md) · 18,949,680 B excess · window model | included in 10.7 | not measured | serious |
| 10.5 | Certify the final size | 10 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | included in 10.7 | not measured | redo |
| 10.5.1 | Regenerate the manifest from a clean checkout | 10.5 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 10.7 | not measured | redo |
| 10.5.2 | Compare hashes of generated sources | 10.5 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 10.7 | not measured | redo |
| 10.5.3 | Run the official source-size measurement on the submission | 10.5 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 10.7 | not measured | redo |
| 10.6 | Check the file and entry caps on the materialized submission | 10 | 2 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [BundlePlan](BundlePlan2752.md) · 780 files · window model | included in 10.7 | not measured | redo |
| 10.6.1 | Count directories and files together and verify at most 1,000 entries | 10.6 | 2 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) · [BundlePlan](BundlePlan2752.md) · 780 files before extras · window model | 850 entries | not measured | serious |
| 10.6.2 | Check the maximum size of any submitted file is at most 8,388,608 bytes | 10.6 | 2 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) · [BundlePlan](BundlePlan2752.md) · 1,917,111 B · window model | 6.8 MiB | not measured | redo |
| 10.6.3 | Recompute the dependency order and namespace boundaries after bundling | 10.6 | 2 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [BundlePlan](BundlePlan2752.md) · 3,199 cross-group edges · window model | included in 10.7 | not measured | redo |
| 10.6.3.1 | Check bundled imports only point to earlier bundles or permitted libraries | 10.6.3 | 2 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) · [BundlePlan](BundlePlan2752.md) · 0 backward violations · window model | included in 10.7 | not measured | redo |
| 10.6.3.2 | Check private names and scoped declarations retain their intended meaning | 10.6.3 | 1 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 10.7 | not measured | redo |
| 10.7 | Source · Allocation | 10 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 27,852 KiB | 53,042,366 B · S | serious |
| 10.7.1 | Source · FinalPProduct | 10.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 7,168 KiB | 13,809,798 B · S | redesign |
| 10.7.1.1 | Source · Product cells excluding guard bundles | 10.7.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 3,840 KiB | 8,321,647 B · S | serious |
| 10.7.1.1.1 | Source · Load 6 width 16 · 1.6.2.1 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 386,581 B · S | serious |
| 10.7.1.1.2 | Source · Load 7 width 16 · 1.6.2.2 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 74,108 B · S | redo |
| 10.7.1.1.3 | Source · Load 8 width 16 · 1.6.2.3 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 97,123 B · S | redo |
| 10.7.1.1.4 | Source · Load 9 width 16 · 1.6.2.4 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 160,455 B · S | redesign |
| 10.7.1.1.5 | Source · Load 10 width 16 · 1.6.2.5 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 165,986 B · S | redesign |
| 10.7.1.1.6 | Source · Load 11 width 16 · 1.6.2.6 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 182,159 B · S | redesign |
| 10.7.1.1.7 | Source · Load 12 width 16 · 1.6.2.7 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 186,959 B · S | redesign |
| 10.7.1.1.8 | Source · Load 13 width 16 · 1.6.2.8 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 192,216 B · S | redesign |
| 10.7.1.1.9 | Source · Load 14 width 16 · 1.6.2.9 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 196,723 B · S | serious |
| 10.7.1.1.10 | Source · Load 15 width 16 · 1.6.2.10 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 201,020 B · S | serious |
| 10.7.1.1.11 | Source · Load 16 width 16 · 1.6.2.11 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 205,492 B · S | serious |
| 10.7.1.1.12 | Source · Load 17 width 16 · 1.6.2.12 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 209,871 B · S | serious |
| 10.7.1.1.13 | Source · Load 18 width 16 · 1.6.2.13 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 214,104 B · S | serious |
| 10.7.1.1.14 | Source · Load 19 width 16 · 1.6.2.14 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 218,223 B · S | serious |
| 10.7.1.1.15 | Source · Load 20 width 16 · 1.6.2.15 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 221,533 B · S | serious |
| 10.7.1.1.16 | Source · Load 21 width 16 · 1.6.2.16 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 225,603 B · S | serious |
| 10.7.1.1.17 | Source · Load 22 width 16 · 1.6.2.17 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 229,147 B · S | serious |
| 10.7.1.1.18 | Source · Load 23 width 16 · 1.6.2.18 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 232,612 B · S | serious |
| 10.7.1.1.19 | Source · Load 24 width 16 · 1.6.2.19 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 235,292 B · S | serious |
| 10.7.1.1.20 | Source · Load 25 width 16 · 1.6.2.20 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 237,614 B · S | serious |
| 10.7.1.1.21 | Source · Load 26 width 16 · 1.6.2.21 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 240,897 B · S | serious |
| 10.7.1.1.22 | Source · Load 27 width 16 · 1.6.2.22 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 243,696 B · S | serious |
| 10.7.1.1.23 | Source · Load 9 width 32 · 1.6.2.23 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 160,575 B · S | redesign |
| 10.7.1.1.24 | Source · Load 10 width 32 · 1.6.2.24 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 166,126 B · S | redesign |
| 10.7.1.1.25 | Source · Load 11 width 32 · 1.6.2.25 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 182,350 B · S | redesign |
| 10.7.1.1.26 | Source · Load 12 width 32 · 1.6.2.26 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 187,213 B · S | redesign |
| 10.7.1.1.27 | Source · Load 13 width 32 · 1.6.2.27 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 192,468 B · S | redesign |
| 10.7.1.1.28 | Source · Load 14 width 32 · 1.6.2.28 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 197,026 B · S | serious |
| 10.7.1.1.29 | Source · Load 15 width 32 · 1.6.2.29 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 201,310 B · S | serious |
| 10.7.1.1.30 | Source · Load 16 width 32 · 1.6.2.30 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 205,863 B · S | serious |
| 10.7.1.1.31 | Source · Load 17 width 32 · 1.6.2.31 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 210,266 B · S | serious |
| 10.7.1.1.32 | Source · Load 18 width 32 · 1.6.2.32 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 214,548 B · S | serious |
| 10.7.1.1.33 | Source · Load 19 width 32 · 1.6.2.33 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 218,701 B · S | serious |
| 10.7.1.1.34 | Source · Load 20 width 32 · 1.6.2.34 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 222,025 B · S | serious |
| 10.7.1.1.35 | Source · Load 21 width 32 · 1.6.2.35 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 226,157 B · S | serious |
| 10.7.1.1.36 | Source · Load 22 width 32 · 1.6.2.36 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 229,751 B · S | serious |
| 10.7.1.1.37 | Source · Load 23 width 32 · 1.6.2.37 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 233,193 B · S | serious |
| 10.7.1.1.38 | Source · Load 24 width 32 · 1.6.2.38 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 235,928 B · S | serious |
| 10.7.1.1.39 | Source · Load 25 width 32 · 1.6.2.39 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 238,872 B · S | serious |
| 10.7.1.1.40 | Source · Load 26 width 32 · 1.6.2.40 | 10.7.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 96 KiB | 241,861 B · S | serious |
| 10.7.1.2 | Source · Cell guard bundles | 10.7.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 320 KiB | 1,305,599 B · S | serious |
| 10.7.1.2.1 | Source · Load 6 width 16 · 1.6.2.1 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 11,815 B · S | redesign |
| 10.7.1.2.2 | Source · Load 7 width 16 · 1.6.2.2 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 30,198 B · S | serious |
| 10.7.1.2.3 | Source · Load 8 width 16 · 1.6.2.3 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 41,584 B · S | serious |
| 10.7.1.2.4 | Source · Load 9 width 16 · 1.6.2.4 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 32,941 B · S | serious |
| 10.7.1.2.5 | Source · Load 10 width 16 · 1.6.2.5 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.6 | Source · Load 11 width 16 · 1.6.2.6 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.7 | Source · Load 12 width 16 · 1.6.2.7 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.8 | Source · Load 13 width 16 · 1.6.2.8 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.9 | Source · Load 14 width 16 · 1.6.2.9 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.10 | Source · Load 15 width 16 · 1.6.2.10 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.11 | Source · Load 16 width 16 · 1.6.2.11 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.12 | Source · Load 17 width 16 · 1.6.2.12 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.13 | Source · Load 18 width 16 · 1.6.2.13 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.14 | Source · Load 19 width 16 · 1.6.2.14 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.15 | Source · Load 20 width 16 · 1.6.2.15 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.16 | Source · Load 21 width 16 · 1.6.2.16 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.17 | Source · Load 22 width 16 · 1.6.2.17 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.18 | Source · Load 23 width 16 · 1.6.2.18 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.19 | Source · Load 24 width 16 · 1.6.2.19 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.20 | Source · Load 25 width 16 · 1.6.2.20 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.21 | Source · Load 26 width 16 · 1.6.2.21 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.22 | Source · Load 27 width 16 · 1.6.2.22 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.23 | Source · Load 9 width 32 · 1.6.2.23 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 32,941 B · S | serious |
| 10.7.1.2.24 | Source · Load 10 width 32 · 1.6.2.24 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.25 | Source · Load 11 width 32 · 1.6.2.25 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.26 | Source · Load 12 width 32 · 1.6.2.26 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.27 | Source · Load 13 width 32 · 1.6.2.27 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.28 | Source · Load 14 width 32 · 1.6.2.28 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.29 | Source · Load 15 width 32 · 1.6.2.29 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.30 | Source · Load 16 width 32 · 1.6.2.30 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.31 | Source · Load 17 width 32 · 1.6.2.31 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.32 | Source · Load 18 width 32 · 1.6.2.32 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.33 | Source · Load 19 width 32 · 1.6.2.33 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.34 | Source · Load 20 width 32 · 1.6.2.34 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.35 | Source · Load 21 width 32 · 1.6.2.35 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.36 | Source · Load 22 width 32 · 1.6.2.36 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.37 | Source · Load 23 width 32 · 1.6.2.37 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.38 | Source · Load 24 width 32 · 1.6.2.38 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.39 | Source · Load 25 width 32 · 1.6.2.39 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.2.40 | Source · Load 26 width 32 · 1.6.2.40 guard | 10.7.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 8 KiB | 33,032 B · S | serious |
| 10.7.1.3 | Source · Shared GBankQ banks | 10.7.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 252 KiB | 225,915 B · S | redo |
| 10.7.1.3.1 | Source · Shared bank for load 7 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,685 B · S | redo |
| 10.7.1.3.2 | Source · Shared bank for load 8 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,685 B · S | redo |
| 10.7.1.3.3 | Source · Shared bank for load 9 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,685 B · S | redo |
| 10.7.1.3.4 | Source · Shared bank for load 10 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.5 | Source · Shared bank for load 11 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.6 | Source · Shared bank for load 12 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.7 | Source · Shared bank for load 13 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.8 | Source · Shared bank for load 14 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.9 | Source · Shared bank for load 15 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.10 | Source · Shared bank for load 16 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.11 | Source · Shared bank for load 17 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.12 | Source · Shared bank for load 18 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.13 | Source · Shared bank for load 19 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.14 | Source · Shared bank for load 20 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.15 | Source · Shared bank for load 21 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.16 | Source · Shared bank for load 22 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.17 | Source · Shared bank for load 23 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.18 | Source · Shared bank for load 24 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.19 | Source · Shared bank for load 25 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.20 | Source · Shared bank for load 26 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.3.21 | Source · Shared bank for load 27 | 10.7.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 12 KiB | 10,770 B · S | redo |
| 10.7.1.4 | Source · Scalar checks | 10.7.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 256 KiB | 85,428 B · S | redo |
| 10.7.1.5 | Source · Rank certificates and bridges | 10.7.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 640 KiB | 897,187 B · S | redesign |
| 10.7.1.6 | Source · FullLow and EBank | 10.7.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 1,400 KiB | 1,845,398 B · S | redesign |
| 10.7.1.7 | Source · Dispatch and shared Product lemmas | 10.7.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 460 KiB | 1,128,624 B · S | serious |
| 10.7.2 | Source · Heavy bills | 10.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` · separate file set outside S · HeavyGateEstimate2752 at `756a6b068` | 4,608 KiB | 14,466,734 B · HeavyGateEstimate2752, file set | serious |
| 10.7.2.1 | Source · H3 | 10.7.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` · HeavyLeanPlan2752 `9b010da33` 2,001,345 B proposed | 2,600 KiB | not measured | redesign |
| 10.7.2.2 | Source · H2m | 10.7.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` · 1,539,521 B shared with H3 | 768 KiB | not measured | redo |
| 10.7.2.3 | Source · H2 | 10.7.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` | 640 KiB | 2,362,983 B · front | serious |
| 10.7.2.4 | Source · H1 | 10.7.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` | 600 KiB | 273,951 B · sweep | redo |
| 10.7.3 | Source · Reader and comparisons | 10.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 2,560 KiB | 24,973 B · S | redo |
| 10.7.3.1 | Source · Physical cache and menu | 10.7.3 | 2 | astra-w19 | low | S | [Resource ledger](ResourceLedger2752.md) · R split below, charged once | 512 KiB | 470,541 B · R 90 files | redo |
| 10.7.3.1.1 | Source · SignMenu · legacy signer menu | 10.7.3.1 | 2 | astra-w19 | med | S | [Resource ledger](ResourceLedger2752.md) · ReaderPhysicalEstimate2752 at `95cbbf0fd` | shared with sibling under 10.7.3.1 | 256,035 B · R 37 files | redo |
| 10.7.3.1.2 | Source · ReaderPhysical, ReaderOwner and ReaderMenu | 10.7.3.1 | 2 | astra-w19 | med | S | [Resource ledger](ResourceLedger2752.md) · ReaderPhysicalEstimate2752 at `95cbbf0fd` | shared with sibling under 10.7.3.1 | 214,506 B · R 53 files | redo |
| 10.7.3.2 | Source · Measure and lookup | 10.7.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 512 KiB | 502,048 B · R 139 files | redo |
| 10.7.3.3 | Source · Nonce and release | 10.7.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 512 KiB | 791,701 B · R 215 files | redesign |
| 10.7.3.4 | Source · Payment and ring read | 10.7.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 512 KiB | 238,009 B · R 50 files | redo |
| 10.7.3.5 | Source · Grid, comparisons and assembly | 10.7.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 512 KiB | 24,973 B · S | redo |
| 10.7.4 | Source · Retained bill | 10.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · separate file set outside S | 1,024 KiB | 1,818,374 B · LowBillDimensions2752, file set | redesign |
| 10.7.4.1 | Source · Direct cases | 10.7.4 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 256 KiB | 1,294,599 B · R 194 files | serious |
| 10.7.4.2 | Source · Walk cases | 10.7.4 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 768 KiB | 523,775 B · R 182 files | redo |
| 10.7.5 | Source · Interior bill | 10.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` · separate file set outside S | 2,048 KiB | 22,533,051 B · LowBillDimensions2752, file set | serious |
| 10.7.5.1 | Source · First profiles | 10.7.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` | 768 KiB | 14,927,750 B · R 115 files | serious |
| 10.7.5.2 | Source · Ordinary transitions | 10.7.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` | 768 KiB | 7,361,182 B · R 523 files | serious |
| 10.7.5.3 | Source · History, tags and readout | 10.7.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` | 512 KiB | 283,189 B · S | redo |
| 10.7.6 | Source · Late bill | 10.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · separate file set outside S | 1,536 KiB | 16,177,836 B · LowBillDimensions2752, file set | serious |
| 10.7.6.1 | Source · Direct | 10.7.6 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 512 KiB | 4,664,498 B · R 257 files | serious |
| 10.7.6.2 | Source · Incomplete | 10.7.6 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 768 KiB | 11,497,298 B · R 689 files | serious |
| 10.7.6.3 | Source · WalkGuardGrid and totals | 10.7.6 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 256 KiB | 16,040 B · R 6 files | redo |
| 10.7.7 | Source · Signer | 10.7 | 2 | astra-w23 | low | S | SignerCensusEstimates2752 · bramcohen/w2-a5-census `7d9904a83` | 2,048 KiB | 15,018,450 B · signer increment · SignerCensusEstimates2752 | serious |
| 10.7.7.1 | Source · A5 and lower builders | 10.7.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 896 KiB | 2,562,653 B · R 444 files | serious |
| 10.7.7.2 | Source · Cap and owner walk | 10.7.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 768 KiB | 1,328,058 B · R 300 files | redesign |
| 10.7.7.3 | Source · Issue wire and signer closure | 10.7.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 384 KiB | 465,981 B · S | redesign |
| 10.7.8 | Source · Image, keygen and verifier | 10.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 1,024 KiB | 1,622,357 B · S | redesign |
| 10.7.8.1 | Source · Image and switch | 10.7.8 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 384 KiB | 403,877 B · S | redesign |
| 10.7.8.2 | Source · Keygen | 10.7.8 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 256 KiB | 144,213 B · S | redo |
| 10.7.8.3 | Source · Verifier | 10.7.8 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 384 KiB | 1,074,267 B · S | serious |
| 10.7.9 | Source · Shared infrastructure and final assembly | 10.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 5,836 KiB | 36,836,068 B · S | serious |
| 10.7.9.1 | Source · Aligned cell applications | 10.7.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 88 KiB | not measured | redo |
| 10.7.9.1.1 | Source · Aligned load 1, width 16 · 1.6.6.1 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.2 | Source · Aligned load 2, width 16 · 1.6.6.2 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.3 | Source · Aligned load 3, width 16 · 1.6.6.3 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.4 | Source · Aligned load 4, width 16 · 1.6.6.4 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.5 | Source · Aligned load 5, width 16 · 1.6.6.5 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.6 | Source · Aligned load 28, width 16 · 1.6.6.6 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.7 | Source · Aligned load 1, width 32 · 1.6.6.7 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.8 | Source · Aligned load 2, width 32 · 1.6.6.8 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.9 | Source · Aligned load 3, width 32 · 1.6.6.9 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.10 | Source · Aligned load 4, width 32 · 1.6.6.10 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.11 | Source · Aligned load 5, width 32 · 1.6.6.11 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.12 | Source · Aligned load 6, width 32 · 1.6.6.12 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.13 | Source · Aligned load 7, width 32 · 1.6.6.13 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.14 | Source · Aligned load 8, width 32 · 1.6.6.14 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.15 | Source · Aligned load 27, width 32 · 1.6.6.15 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.16 | Source · Aligned load 28, width 32 · 1.6.6.16 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.17 | Source · Aligned load 1, width 64 · 1.6.6.17 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.18 | Source · Aligned load 2, width 64 · 1.6.6.18 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.19 | Source · Aligned load 3, width 64 · 1.6.6.19 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.20 | Source · Aligned load 4, width 64 · 1.6.6.20 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.21 | Source · Aligned load 5, width 64 · 1.6.6.21 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.22 | Source · Aligned load 6, width 64 · 1.6.6.22 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.23 | Source · Aligned load 7, width 64 · 1.6.6.23 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.24 | Source · Aligned load 8, width 64 · 1.6.6.24 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.25 | Source · Aligned load 9, width 64 · 1.6.6.25 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.26 | Source · Aligned load 10, width 64 · 1.6.6.26 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.27 | Source · Aligned load 11, width 64 · 1.6.6.27 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.28 | Source · Aligned load 12, width 64 · 1.6.6.28 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.29 | Source · Aligned load 13, width 64 · 1.6.6.29 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.30 | Source · Aligned load 14, width 64 · 1.6.6.30 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.31 | Source · Aligned load 15, width 64 · 1.6.6.31 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.32 | Source · Aligned load 16, width 64 · 1.6.6.32 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.33 | Source · Aligned load 17, width 64 · 1.6.6.33 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.34 | Source · Aligned load 18, width 64 · 1.6.6.34 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.35 | Source · Aligned load 19, width 64 · 1.6.6.35 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.36 | Source · Aligned load 20, width 64 · 1.6.6.36 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.37 | Source · Aligned load 21, width 64 · 1.6.6.37 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.38 | Source · Aligned load 22, width 64 · 1.6.6.38 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.39 | Source · Aligned load 23, width 64 · 1.6.6.39 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.40 | Source · Aligned load 24, width 64 · 1.6.6.40 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.41 | Source · Aligned load 25, width 64 · 1.6.6.41 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.42 | Source · Aligned load 26, width 64 · 1.6.6.42 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.43 | Source · Aligned load 27, width 64 · 1.6.6.43 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.1.44 | Source · Aligned load 28, width 64 · 1.6.6.44 | 10.7.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate source bytes | 2 KiB | not measured | redo |
| 10.7.9.2 | Source · Quiet and guard infrastructure | 10.7.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 448 KiB | 471,373 B · S | redesign |
| 10.7.9.3 | Source · Rim arithmetic | 10.7.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 1,024 KiB | 7,494,016 B · S | serious |
| 10.7.9.4 | Source · Chain outside Product | 10.7.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 768 KiB | 3,067,407 B · S | serious |
| 10.7.9.5 | Source · Paired and ordinary | 10.7.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 768 KiB | 3,934,162 B · S | serious |
| 10.7.9.6 | Source · Other FinalP and columns | 10.7.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 512 KiB | 969,669 B · S | redesign |
| 10.7.9.7 | Source · Transport and outside | 10.7.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 640 KiB | 2,451,802 B · S | serious |
| 10.7.9.8 | Source · Shared dependencies and remaining roots | 10.7.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 1,588 KiB | 18,447,639 B · S | serious |

## 11. Checking time

| id | statement | consumed by | stage | owner | risk | size | evidence | budget | measured | verdict |
|---|---|---|---:|---|---|---|---|---|---|---|
| 11 | Check the complete contest closure in under ten hours | 0 | 1 | astra-w23 | low | L | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | 30,600 s | 142,875 s · C incl. failure | serious |
| 11.1 | Characterize the measured module costs | 11 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | 30,600 s | 142,875 s · C incl. failure | serious |
| 11.1.1 | Identify the measured modules and distinguish stopped jobs | 11.1 | 2 | astra-w23 | med | M | capsplit3_costs.tsv · direct computation over rc_ok, seconds and peak_GB | 30,600 s | 142,875 s · C incl. failure | serious |
| 11.1.2 | Separate time in reused dependencies from time in the submitted closure | 11.1 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [measurement method](#resource-checks) · [BundlePlan](BundlePlan2752.md) | included in 11.5 | 664 names, 125,677 s in common · S and C | redo |
| 11.1.3 | Use 600 minutes wall on two CPUs for build, export and kernel replay | 11.1 | 2 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | included in 11.5 | not measured | redo |
| 11.2 | Reduce Product cost | 11 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [ResourceLedger](ResourceLedger2752.md) | 6,500 s | 125,184 s · C incl. failure | serious |
| 11.2.1 | Fold the scalar selector before maximizing | 11.2 | 5 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | 400 s | 8,344 s · C incl. failure | serious |
| 11.2.1.1 | Check survivorTotals lookup at i+j | 11.2.1 | 5 | astra-w23 | low | S | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.2.1.2 | Validate selected_exactRad_le on the new common selector | 11.2.1 | 1 | astra-w23 | low | S | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [measurement method](#resource-checks) | included in 11.5 | not measured | redo |
| 11.2.2 | Batch the fast step lane comparisons | 11.2 | 3 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.2.2.1 | Prove the 143-bit guard precludes carries | 11.2.2 | 3 | astra-w23 | low | S | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.2.2.2 | Derive all 48 per-lane inequalities | 11.2.2 | 3 | astra-w23 | low | S | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.2.3 | Replace the monotonicity scan by an adjacent-word comparison | 11.2 | 3 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.2.3.1 | Prove the shifted word test implies adjacent comparisons | 11.2.3 | 3 | astra-w23 | low | S | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.2.4 | Check repeated endpoint padding | 11.2 | 3 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.2.4.1 | Transport equality at both endpoints through weak monotonicity | 11.2.4 | 3 | astra-w23 | low | S | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.2.5 | Reduce contract and guard work on the remaining hot cells | 11.2 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [ProductWork](ProductWork2752.md) · 85,900,596 lane comparisons · generic model | included in 11.5 | not measured | redesign |
| 11.3 | Reduce the rest of the graph | 11 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [ResourceLedger](ResourceLedger2752.md) | included in 11.5 | 17,691 s outside Product · C | redo |
| 11.3.1 | Remove the timed ChainBins dependencies | 11.3 | 5 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.3.1.1 | Confirm the 110 measured names are absent after full integration | 11.3.1 | 1 | astra-w23 | low | S | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [measurement method](#resource-checks) | included in 11.5 | not measured | redo |
| 11.3.2 | Budget the other heavy and retained computations | 11.3 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [ResourceLedger](ResourceLedger2752.md) · 8,300 s combined allocation · heavy and retain | included in 11.5 | not measured | redo |
| 11.3.3 | Reconcile the runtime cost of source regeneration | 11.3 | 1 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 11.5 | not measured | redo |
| 11.4 | Check the whole submission | 11 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | included in 11.5 | not measured | redo |
| 11.4.1 | Confirm the same target and toolchain as the final size run | 11.4 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 11.5 | not measured | redo |
| 11.4.2 | Measure the official clean run to completion | 11.4 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 11.5 | not measured | redo |
| 11.4.3 | Compare elapsed time with 36,000 seconds | 11.4 | 2 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) · [BundlePlan](BundlePlan2752.md) · 62,838.5 s ideal two-worker floor · name model | included in 11.5 | not measured | serious |
| 11.4.4 | Include export and kernel replay in the measured wall time | 11.4 | 1 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | included in 11.5 | not measured | redo |
| 11.4.4.1 | Record clean build start and completion under the two CPU limit | 11.4.4 | 1 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 11.5 | not measured | redo |
| 11.4.4.2 | Record successful export of the submitted declarations | 11.4.4 | 1 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 11.5 | not measured | redo |
| 11.4.4.3 | Record kernel replay completion and the wall clock end time | 11.4.4 | 1 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 11.5 | not measured | redo |
| 11.5 | Build and replay · Allocation | 11 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 30,600 s | 142,875 s · C incl. failure | serious |
| 11.5.1 | Build and replay · FinalPProduct | 11.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 6,500 s | 125,184 s · C incl. failure | serious |
| 11.5.1.1 | Build and replay · Product cells excluding guard bundles | 11.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 4,000 s | 89,206 s · C | serious |
| 11.5.1.1.1 | Build and replay · Load 6 width 16 · 1.6.2.1 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 849.31 s · R 11/11 | serious |
| 11.5.1.1.2 | Build and replay · Load 7 width 16 · 1.6.2.2 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 516 s · C | serious |
| 11.5.1.1.3 | Build and replay · Load 8 width 16 · 1.6.2.3 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 724 s · C | serious |
| 11.5.1.1.4 | Build and replay · Load 9 width 16 · 1.6.2.4 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,019 s · C | serious |
| 11.5.1.1.5 | Build and replay · Load 10 width 16 · 1.6.2.5 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 50 s · C | redo |
| 11.5.1.1.6 | Build and replay · Load 11 width 16 · 1.6.2.6 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,047 s · C | serious |
| 11.5.1.1.7 | Build and replay · Load 12 width 16 · 1.6.2.7 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,441 s · C | serious |
| 11.5.1.1.8 | Build and replay · Load 13 width 16 · 1.6.2.8 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,364 s · C | serious |
| 11.5.1.1.9 | Build and replay · Load 14 width 16 · 1.6.2.9 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,190 s · C | serious |
| 11.5.1.1.10 | Build and replay · Load 15 width 16 · 1.6.2.10 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,028 s · C | serious |
| 11.5.1.1.11 | Build and replay · Load 16 width 16 · 1.6.2.11 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,113 s · C | serious |
| 11.5.1.1.12 | Build and replay · Load 17 width 16 · 1.6.2.12 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 1,931 s · C | serious |
| 11.5.1.1.13 | Build and replay · Load 18 width 16 · 1.6.2.13 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,008 s · C | serious |
| 11.5.1.1.14 | Build and replay · Load 19 width 16 · 1.6.2.14 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,214 s · C | serious |
| 11.5.1.1.15 | Build and replay · Load 20 width 16 · 1.6.2.15 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,406 s · C | serious |
| 11.5.1.1.16 | Build and replay · Load 21 width 16 · 1.6.2.16 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,627 s · C | serious |
| 11.5.1.1.17 | Build and replay · Load 22 width 16 · 1.6.2.17 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,861 s · C | serious |
| 11.5.1.1.18 | Build and replay · Load 23 width 16 · 1.6.2.18 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 3,025 s · C | serious |
| 11.5.1.1.19 | Build and replay · Load 24 width 16 · 1.6.2.19 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 3,748 s · C | serious |
| 11.5.1.1.20 | Build and replay · Load 25 width 16 · 1.6.2.20 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,649 s · C | serious |
| 11.5.1.1.21 | Build and replay · Load 26 width 16 · 1.6.2.21 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,665 s · C | serious |
| 11.5.1.1.22 | Build and replay · Load 27 width 16 · 1.6.2.22 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,860 s · C | serious |
| 11.5.1.1.23 | Build and replay · Load 9 width 32 · 1.6.2.23 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,102 s · C | serious |
| 11.5.1.1.24 | Build and replay · Load 10 width 32 · 1.6.2.24 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 53 s · C | redo |
| 11.5.1.1.25 | Build and replay · Load 11 width 32 · 1.6.2.25 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,066 s · C | serious |
| 11.5.1.1.26 | Build and replay · Load 12 width 32 · 1.6.2.26 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,460 s · C | serious |
| 11.5.1.1.27 | Build and replay · Load 13 width 32 · 1.6.2.27 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,346 s · C | serious |
| 11.5.1.1.28 | Build and replay · Load 14 width 32 · 1.6.2.28 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,054 s · C | serious |
| 11.5.1.1.29 | Build and replay · Load 15 width 32 · 1.6.2.29 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,109 s · C | serious |
| 11.5.1.1.30 | Build and replay · Load 16 width 32 · 1.6.2.30 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,140 s · C | serious |
| 11.5.1.1.31 | Build and replay · Load 17 width 32 · 1.6.2.31 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,003 s · C | serious |
| 11.5.1.1.32 | Build and replay · Load 18 width 32 · 1.6.2.32 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,091 s · C | serious |
| 11.5.1.1.33 | Build and replay · Load 19 width 32 · 1.6.2.33 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,275 s · C | serious |
| 11.5.1.1.34 | Build and replay · Load 20 width 32 · 1.6.2.34 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,667 s · C | serious |
| 11.5.1.1.35 | Build and replay · Load 21 width 32 · 1.6.2.35 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,467 s · C | serious |
| 11.5.1.1.36 | Build and replay · Load 22 width 32 · 1.6.2.36 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 3,156 s · C | serious |
| 11.5.1.1.37 | Build and replay · Load 23 width 32 · 1.6.2.37 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,789 s · C | serious |
| 11.5.1.1.38 | Build and replay · Load 24 width 32 · 1.6.2.38 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 5,760 s · C | serious |
| 11.5.1.1.39 | Build and replay · Load 25 width 32 · 1.6.2.39 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,511 s · C | serious |
| 11.5.1.1.40 | Build and replay · Load 26 width 32 · 1.6.2.40 | 11.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 100 s | 2,671 s · C | serious |
| 11.5.1.2 | Build and replay · Cell guard bundles | 11.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 400 s | 22,036 s · C | serious |
| 11.5.1.2.1 | Build and replay · Load 6 width 16 · 1.6.2.1 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 37.01 s · R 2/3 | serious |
| 11.5.1.2.2 | Build and replay · Load 7 width 16 · 1.6.2.2 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 421 s · C | serious |
| 11.5.1.2.3 | Build and replay · Load 8 width 16 · 1.6.2.3 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 602 s · C | serious |
| 11.5.1.2.4 | Build and replay · Load 9 width 16 · 1.6.2.4 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 630 s · C | serious |
| 11.5.1.2.5 | Build and replay · Load 10 width 16 · 1.6.2.5 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 673.19 s · R 1/1 | serious |
| 11.5.1.2.6 | Build and replay · Load 11 width 16 · 1.6.2.6 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 627 s · C | serious |
| 11.5.1.2.7 | Build and replay · Load 12 width 16 · 1.6.2.7 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 698 s · C | serious |
| 11.5.1.2.8 | Build and replay · Load 13 width 16 · 1.6.2.8 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 567 s · C | serious |
| 11.5.1.2.9 | Build and replay · Load 14 width 16 · 1.6.2.9 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 550 s · C | serious |
| 11.5.1.2.10 | Build and replay · Load 15 width 16 · 1.6.2.10 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 556 s · C | serious |
| 11.5.1.2.11 | Build and replay · Load 16 width 16 · 1.6.2.11 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 545 s · C | serious |
| 11.5.1.2.12 | Build and replay · Load 17 width 16 · 1.6.2.12 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 537 s · C | serious |
| 11.5.1.2.13 | Build and replay · Load 18 width 16 · 1.6.2.13 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 549 s · C | serious |
| 11.5.1.2.14 | Build and replay · Load 19 width 16 · 1.6.2.14 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 579 s · C | serious |
| 11.5.1.2.15 | Build and replay · Load 20 width 16 · 1.6.2.15 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 632 s · C | serious |
| 11.5.1.2.16 | Build and replay · Load 21 width 16 · 1.6.2.16 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 719 s · C | serious |
| 11.5.1.2.17 | Build and replay · Load 22 width 16 · 1.6.2.17 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 676 s · C | serious |
| 11.5.1.2.18 | Build and replay · Load 23 width 16 · 1.6.2.18 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 709 s · C | serious |
| 11.5.1.2.19 | Build and replay · Load 24 width 16 · 1.6.2.19 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 587 s · C | serious |
| 11.5.1.2.20 | Build and replay · Load 25 width 16 · 1.6.2.20 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 569 s · C | serious |
| 11.5.1.2.21 | Build and replay · Load 26 width 16 · 1.6.2.21 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 549 s · C | serious |
| 11.5.1.2.22 | Build and replay · Load 27 width 16 · 1.6.2.22 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 637 s · C | serious |
| 11.5.1.2.23 | Build and replay · Load 9 width 32 · 1.6.2.23 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 632 s · C | serious |
| 11.5.1.2.24 | Build and replay · Load 10 width 32 · 1.6.2.24 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 660.48 s · R 1/1 | serious |
| 11.5.1.2.25 | Build and replay · Load 11 width 32 · 1.6.2.25 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 612 s · C | serious |
| 11.5.1.2.26 | Build and replay · Load 12 width 32 · 1.6.2.26 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 644 s · C | serious |
| 11.5.1.2.27 | Build and replay · Load 13 width 32 · 1.6.2.27 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 554 s · C | serious |
| 11.5.1.2.28 | Build and replay · Load 14 width 32 · 1.6.2.28 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 559 s · C | serious |
| 11.5.1.2.29 | Build and replay · Load 15 width 32 · 1.6.2.29 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 550 s · C | serious |
| 11.5.1.2.30 | Build and replay · Load 16 width 32 · 1.6.2.30 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 503 s · C | serious |
| 11.5.1.2.31 | Build and replay · Load 17 width 32 · 1.6.2.31 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 491 s · C | serious |
| 11.5.1.2.32 | Build and replay · Load 18 width 32 · 1.6.2.32 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 548 s · C | serious |
| 11.5.1.2.33 | Build and replay · Load 19 width 32 · 1.6.2.33 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 565 s · C | serious |
| 11.5.1.2.34 | Build and replay · Load 20 width 32 · 1.6.2.34 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 518 s · C | serious |
| 11.5.1.2.35 | Build and replay · Load 21 width 32 · 1.6.2.35 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 721 s · C | serious |
| 11.5.1.2.36 | Build and replay · Load 22 width 32 · 1.6.2.36 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 689 s · C | serious |
| 11.5.1.2.37 | Build and replay · Load 23 width 32 · 1.6.2.37 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 725 s · C | serious |
| 11.5.1.2.38 | Build and replay · Load 24 width 32 · 1.6.2.38 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 600 s · C | serious |
| 11.5.1.2.39 | Build and replay · Load 25 width 32 · 1.6.2.39 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 628 s · C | serious |
| 11.5.1.2.40 | Build and replay · Load 26 width 32 · 1.6.2.40 guard | 11.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 s | 558 s · C | serious |
| 11.5.1.3 | Build and replay · Shared GBankQ banks | 11.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 420 s | 2,786 s · C | serious |
| 11.5.1.3.1 | Build and replay · Shared bank for load 7 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 146 s · C | serious |
| 11.5.1.3.2 | Build and replay · Shared bank for load 8 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 123 s · C | serious |
| 11.5.1.3.3 | Build and replay · Shared bank for load 9 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 159 s · C | serious |
| 11.5.1.3.4 | Build and replay · Shared bank for load 10 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 57.11 s · R 3/3 | serious |
| 11.5.1.3.5 | Build and replay · Shared bank for load 11 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 108 s · C | serious |
| 11.5.1.3.6 | Build and replay · Shared bank for load 12 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 119 s · C | serious |
| 11.5.1.3.7 | Build and replay · Shared bank for load 13 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 117 s · C | serious |
| 11.5.1.3.8 | Build and replay · Shared bank for load 14 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 123 s · C | serious |
| 11.5.1.3.9 | Build and replay · Shared bank for load 15 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 158 s · C | serious |
| 11.5.1.3.10 | Build and replay · Shared bank for load 16 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 168 s · C | serious |
| 11.5.1.3.11 | Build and replay · Shared bank for load 17 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 111 s · C | serious |
| 11.5.1.3.12 | Build and replay · Shared bank for load 18 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 139 s · C | serious |
| 11.5.1.3.13 | Build and replay · Shared bank for load 19 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 161 s · C | serious |
| 11.5.1.3.14 | Build and replay · Shared bank for load 20 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 164 s · C | serious |
| 11.5.1.3.15 | Build and replay · Shared bank for load 21 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 189 s · C | serious |
| 11.5.1.3.16 | Build and replay · Shared bank for load 22 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 117 s · C | serious |
| 11.5.1.3.17 | Build and replay · Shared bank for load 23 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 160 s · C | serious |
| 11.5.1.3.18 | Build and replay · Shared bank for load 24 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 125 s · C | serious |
| 11.5.1.3.19 | Build and replay · Shared bank for load 25 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 88 s · C | serious |
| 11.5.1.3.20 | Build and replay · Shared bank for load 26 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 161 s · C | serious |
| 11.5.1.3.21 | Build and replay · Shared bank for load 27 | 11.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 20 s | 150 s · C | serious |
| 11.5.1.4 | Build and replay · Scalar checks | 11.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 400 s | 8,344 s · C incl. failure | serious |
| 11.5.1.5 | Build and replay · Rank certificates and bridges | 11.5.1 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 320 s | not measured | redo |
| 11.5.1.6 | Build and replay · FullLow and EBank | 11.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 620 s | 2,719 s · C | serious |
| 11.5.1.7 | Build and replay · Dispatch and shared Product lemmas | 11.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 340 s | 93 s · C | redo |
| 11.5.2 | Build and replay · Heavy bills | 11.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` · HeavyGateEstimate2752 at `756a6b068` | 6,900 s | not measured | serious |
| 11.5.2.1 | Build and replay · H3 | 11.5.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` · HeavyGateEstimate2752 at `756a6b068` · HeavyLeanPlan2752 `9b010da33` 1,691–3,238 s proxy | 4,000 s | not measured | redesign |
| 11.5.2.2 | Build and replay · H2m | 11.5.2 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` | 1,100 s | not measured | redo |
| 11.5.2.3 | Build and replay · H2 | 11.5.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` · 4,380 s front proxy alone | 1,000 s | not measured | serious |
| 11.5.2.4 | Build and replay · H1 | 11.5.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` · 446–5,516 s dense proxy | 800 s | not measured | redesign |
| 11.5.3 | Build and replay · Reader and comparisons | 11.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 2,400 s | 672 s · C | redo |
| 11.5.3.1 | Build and replay · Physical cache and menu | 11.5.3 | 2 | astra-w19 | low | S | [Resource ledger](ResourceLedger2752.md) · R split below, charged once | 490 s | 771.87 s · R 20/90 | redesign |
| 11.5.3.1.1 | Build and replay · SignMenu · legacy signer menu | 11.5.3.1 | 2 | astra-w19 | high | S | [Resource ledger](ResourceLedger2752.md) · ReaderPhysicalEstimate2752 at `95cbbf0fd` | shared with sibling under 11.5.3.1 | 771.87 s · R 20/37 | redesign |
| 11.5.3.1.2 | Build and replay · ReaderPhysical, ReaderOwner and ReaderMenu | 11.5.3.1 | 1 | astra-w19 | high | S | [Resource ledger](ResourceLedger2752.md) · ReaderPhysicalEstimate2752 at `95cbbf0fd` | shared with sibling under 11.5.3.1 | not measured · R 0/53 | redo |
| 11.5.3.2 | Build and replay · Measure and lookup | 11.5.3 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 460 s | not measured | redo |
| 11.5.3.3 | Build and replay · Nonce and release | 11.5.3 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 490 s | not measured | redo |
| 11.5.3.4 | Build and replay · Payment and ring read | 11.5.3 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 490 s | not measured | redo |
| 11.5.3.5 | Build and replay · Grid, comparisons and assembly | 11.5.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 470 s | 672 s · C | redesign |
| 11.5.4 | Build and replay · Retained bill | 11.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 1,400 s | not measured | redo |
| 11.5.4.1 | Build and replay · Direct cases | 11.5.4 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 300 s | not measured | redo |
| 11.5.4.2 | Build and replay · Walk cases | 11.5.4 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 1,100 s | not measured | redo |
| 11.5.5 | Build and replay · Interior bill | 11.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` · 3,919 s dense at 10 μs | 2,700 s | not measured | redesign |
| 11.5.5.1 | Build and replay · First profiles | 11.5.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` | 900 s | not measured | redo |
| 11.5.5.2 | Build and replay · Ordinary transitions | 11.5.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` | 1,200 s | not measured | redo |
| 11.5.5.3 | Build and replay · History, tags and readout | 11.5.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` | 600 s | not measured | redo |
| 11.5.6 | Build and replay · Late bill | 11.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · about 3,000 s isolated sample | 2,100 s | not measured | redesign |
| 11.5.6.1 | Build and replay · Direct | 11.5.6 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · 2,489.11 s pooled families alone | 600 s | not measured | serious |
| 11.5.6.2 | Build and replay · Incomplete | 11.5.6 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 1,200 s | not measured | redo |
| 11.5.6.3 | Build and replay · WalkGuardGrid and totals | 11.5.6 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 300 s | not measured | redo |
| 11.5.7 | Build and replay · Signer | 11.5 | 2 | astra-w23 | low | S | SignerCensusEstimates2752 · bramcohen/w2-a5-census `7d9904a83` | 1,400 s | 24,644.02 serial s · 596 matched, incl. shared · SignerCensusEstimates2752 | serious |
| 11.5.7.1 | Build and replay · A5 and lower builders | 11.5.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 600 s | 766.29 s · R 20/444 | redesign |
| 11.5.7.2 | Build and replay · Cap and owner walk | 11.5.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 500 s | 1,712.30 s · R 37/300 | serious |
| 11.5.7.3 | Build and replay · Issue wire and signer closure | 11.5.7 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 300 s | not measured | redo |
| 11.5.8 | Build and replay · Image, keygen and verifier | 11.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 900 s | not measured | redo |
| 11.5.8.1 | Build and replay · Image and switch | 11.5.8 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 300 s | not measured | redo |
| 11.5.8.2 | Build and replay · Keygen | 11.5.8 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 200 s | not measured | redo |
| 11.5.8.3 | Build and replay · Verifier | 11.5.8 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 400 s | not measured | redo |
| 11.5.9 | Build and replay · Shared infrastructure and final assembly | 11.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 6,300 s | 17,019 s · C | serious |
| 11.5.9.1 | Build and replay · Aligned cell applications | 11.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 88 s | not measured | redo |
| 11.5.9.1.1 | Build and replay · Aligned load 1, width 16 · 1.6.6.1 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.2 | Build and replay · Aligned load 2, width 16 · 1.6.6.2 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.3 | Build and replay · Aligned load 3, width 16 · 1.6.6.3 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.4 | Build and replay · Aligned load 4, width 16 · 1.6.6.4 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.5 | Build and replay · Aligned load 5, width 16 · 1.6.6.5 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.6 | Build and replay · Aligned load 28, width 16 · 1.6.6.6 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.7 | Build and replay · Aligned load 1, width 32 · 1.6.6.7 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.8 | Build and replay · Aligned load 2, width 32 · 1.6.6.8 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.9 | Build and replay · Aligned load 3, width 32 · 1.6.6.9 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.10 | Build and replay · Aligned load 4, width 32 · 1.6.6.10 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.11 | Build and replay · Aligned load 5, width 32 · 1.6.6.11 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.12 | Build and replay · Aligned load 6, width 32 · 1.6.6.12 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.13 | Build and replay · Aligned load 7, width 32 · 1.6.6.13 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.14 | Build and replay · Aligned load 8, width 32 · 1.6.6.14 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.15 | Build and replay · Aligned load 27, width 32 · 1.6.6.15 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.16 | Build and replay · Aligned load 28, width 32 · 1.6.6.16 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.17 | Build and replay · Aligned load 1, width 64 · 1.6.6.17 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.18 | Build and replay · Aligned load 2, width 64 · 1.6.6.18 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.19 | Build and replay · Aligned load 3, width 64 · 1.6.6.19 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.20 | Build and replay · Aligned load 4, width 64 · 1.6.6.20 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.21 | Build and replay · Aligned load 5, width 64 · 1.6.6.21 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.22 | Build and replay · Aligned load 6, width 64 · 1.6.6.22 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.23 | Build and replay · Aligned load 7, width 64 · 1.6.6.23 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.24 | Build and replay · Aligned load 8, width 64 · 1.6.6.24 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.25 | Build and replay · Aligned load 9, width 64 · 1.6.6.25 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.26 | Build and replay · Aligned load 10, width 64 · 1.6.6.26 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.27 | Build and replay · Aligned load 11, width 64 · 1.6.6.27 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.28 | Build and replay · Aligned load 12, width 64 · 1.6.6.28 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.29 | Build and replay · Aligned load 13, width 64 · 1.6.6.29 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.30 | Build and replay · Aligned load 14, width 64 · 1.6.6.30 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.31 | Build and replay · Aligned load 15, width 64 · 1.6.6.31 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.32 | Build and replay · Aligned load 16, width 64 · 1.6.6.32 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.33 | Build and replay · Aligned load 17, width 64 · 1.6.6.33 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.34 | Build and replay · Aligned load 18, width 64 · 1.6.6.34 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.35 | Build and replay · Aligned load 19, width 64 · 1.6.6.35 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.36 | Build and replay · Aligned load 20, width 64 · 1.6.6.36 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.37 | Build and replay · Aligned load 21, width 64 · 1.6.6.37 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.38 | Build and replay · Aligned load 22, width 64 · 1.6.6.38 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.39 | Build and replay · Aligned load 23, width 64 · 1.6.6.39 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.40 | Build and replay · Aligned load 24, width 64 · 1.6.6.40 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.41 | Build and replay · Aligned load 25, width 64 · 1.6.6.41 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.42 | Build and replay · Aligned load 26, width 64 · 1.6.6.42 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.43 | Build and replay · Aligned load 27, width 64 · 1.6.6.43 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.1.44 | Build and replay · Aligned load 28, width 64 · 1.6.6.44 | 11.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate launches | 2 s | not measured | redo |
| 11.5.9.2 | Build and replay · Quiet and guard infrastructure | 11.5.9 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 600 s | not measured | redo |
| 11.5.9.3 | Build and replay · Rim arithmetic | 11.5.9 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 1,250 s | not measured | redo |
| 11.5.9.4 | Build and replay · Chain outside Product | 11.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 900 s | 16,311 s · C | serious |
| 11.5.9.5 | Build and replay · Paired and ordinary | 11.5.9 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 900 s | not measured | redo |
| 11.5.9.6 | Build and replay · Other FinalP and columns | 11.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 500 s | 375 s · C | redo |
| 11.5.9.7 | Build and replay · Transport and outside | 11.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 750 s | 43 s · C | redo |
| 11.5.9.8 | Build and replay · Shared dependencies and remaining roots | 11.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 1,312 s | 290 s · C | redo |

## 12. Peak memory

| id | statement | consumed by | stage | owner | risk | size | evidence | budget | measured | verdict |
|---|---|---|---:|---|---|---|---|---|---|---|
| 12 | Keep every checked module within the 24 GiB limit | 0 | 1 | astra-w23 | low | L | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | 20 GiB shared | 15.8 GB · C incl. failure | redesign |
| 12.1 | Measure peak memory per module | 12 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | 10 GiB per process | 15.8 GB · C incl. failure | redesign |
| 12.1.1 | Review capsplit3 failures separately from completed modules | 12.1 | 2 | astra-w23 | med | M | capsplit3_costs.tsv · direct computation over rc_ok, seconds and peak_GB | included in 12.5 | not measured | redo |
| 12.1.2 | Largest successful peak in capsplit3_costs.tsv is 15.8 reported GB for ProductScalarCellsD | 12.1 | 2 | astra-w23 | med | M | capsplit3_costs.tsv · direct computation over rc_ok, seconds and peak_GB | 10 GiB per process | 15.8 GB · C incl. failure | redesign |
| 12.1.3 | Separate the local queue cap from the contest limit | 12.1 | 2 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | included in 12.5 | not measured | redo |
| 12.2 | Reduce the peak | 12 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [ResourceLedger](ResourceLedger2752.md) | included in 12.5 | 15.8 GB · C | redesign |
| 12.2.1 | Split the C and E scalar continuations | 12.2 | 5 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 12.5 | not measured | redo |
| 12.2.1.1 | Measure q=26 and q=27 at width 16 separately | 12.2.1 | 1 | astra-w23 | low | S | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [measurement method](#resource-checks) | included in 12.5 | not measured | redo |
| 12.2.2 | Check each block slice against its unchanged interval | 12.2 | 5 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 12.5 | not measured | redo |
| 12.2.2.1 | Join the five half-open ranges and recheck the block statement | 12.2.2 | 5 | astra-w23 | low | S | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 | included in 12.5 | not measured | redo |
| 12.2.3 | Recheck A through E under the queue memory cap | 12.2 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [measurement method](#resource-checks) · [ResourceLedger](ResourceLedger2752.md) | included in 12.5 | 15.8 GB before scalar changes · C | redesign |
| 12.2.4 | Reduce any remaining failing cell, plane or guard peak | 12.2 | 2 | astra-w23 | med | M | bramcohen/astra-w23-product `1430b5574` ProductCuts2752 · [ProductWork](ProductWork2752.md) | included in 12.5 | 11.5 GB unchanged Product maximum · C | redesign |
| 12.3 | Check the whole submission | 12 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | included in 12.5 | not measured | redo |
| 12.3.1 | Record each module peak under the official checker | 12.3 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 12.5 | not measured | redo |
| 12.3.2 | Check every exit status and detect truncated runs | 12.3 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 12.5 | not measured | redo |
| 12.3.3 | Compare the maximum against 24 × 2^30 bytes | 12.3 | 1 | astra-w23 | med | M | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | included in 12.5 | not measured | redo |
| 12.4 | Bound the entire verifier process group by 24 GiB without swap | 12 | 1 | astra-w23 | med | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) | 20 GiB shared | not measured | redo |
| 12.4.1 | Include resident mapped dependencies shared across processes in the group measurement | 12.4 | 1 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | 20 GiB shared | not measured | redo |
| 12.4.2 | Measure peak usage under the submitted concurrency during build, export and replay | 12.4 | 1 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | 20 GiB shared | not measured | redo |
| 12.4.3 | Check the group has no out of memory kills or swap use | 12.4 | 1 | astra-w23 | low | S | [Gate plan](../Uniform2754GatePlan.md) and [Checklist §4](../CHECKLIST.md) · [measurement method](#resource-checks) | 20 GiB shared | not measured | redo |
| 12.5 | Peak · Allocation | 12 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 2 × 10 GiB | 15.8 GB · C incl. failure | redesign |
| 12.5.1 | Peak · FinalPProduct | 12.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 15.8 GB · C incl. failure | redesign |
| 12.5.1.1 | Peak · Product cells excluding guard bundles | 12.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.1 | Peak · Load 6 width 16 · 1.6.2.1 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 11,711,283,200 B · R 11/11 | redesign |
| 12.5.1.1.2 | Peak · Load 7 width 16 · 1.6.2.2 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.9 GB · C | redo |
| 12.5.1.1.3 | Peak · Load 8 width 16 · 1.6.2.3 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 8.8 GB · C | redo |
| 12.5.1.1.4 | Peak · Load 9 width 16 · 1.6.2.4 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.5 | Peak · Load 10 width 16 · 1.6.2.5 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.1.6 | Peak · Load 11 width 16 · 1.6.2.6 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.7 | Peak · Load 12 width 16 · 1.6.2.7 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.8 | Peak · Load 13 width 16 · 1.6.2.8 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.9 | Peak · Load 14 width 16 · 1.6.2.9 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.10 | Peak · Load 15 width 16 · 1.6.2.10 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.9 GB · C | redo |
| 12.5.1.1.11 | Peak · Load 16 width 16 · 1.6.2.11 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.12 | Peak · Load 17 width 16 · 1.6.2.12 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.13 | Peak · Load 18 width 16 · 1.6.2.13 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.14 | Peak · Load 19 width 16 · 1.6.2.14 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.15 | Peak · Load 20 width 16 · 1.6.2.15 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.16 | Peak · Load 21 width 16 · 1.6.2.16 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.17 | Peak · Load 22 width 16 · 1.6.2.17 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.9 GB · C | redo |
| 12.5.1.1.18 | Peak · Load 23 width 16 · 1.6.2.18 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.19 | Peak · Load 24 width 16 · 1.6.2.19 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.20 | Peak · Load 25 width 16 · 1.6.2.20 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.21 | Peak · Load 26 width 16 · 1.6.2.21 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.22 | Peak · Load 27 width 16 · 1.6.2.22 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.23 | Peak · Load 9 width 32 · 1.6.2.23 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.24 | Peak · Load 10 width 32 · 1.6.2.24 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.5 GB · C | redo |
| 12.5.1.1.25 | Peak · Load 11 width 32 · 1.6.2.25 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.26 | Peak · Load 12 width 32 · 1.6.2.26 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.27 | Peak · Load 13 width 32 · 1.6.2.27 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.28 | Peak · Load 14 width 32 · 1.6.2.28 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.29 | Peak · Load 15 width 32 · 1.6.2.29 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.30 | Peak · Load 16 width 32 · 1.6.2.30 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.9 GB · C | redo |
| 12.5.1.1.31 | Peak · Load 17 width 32 · 1.6.2.31 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.32 | Peak · Load 18 width 32 · 1.6.2.32 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.33 | Peak · Load 19 width 32 · 1.6.2.33 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.34 | Peak · Load 20 width 32 · 1.6.2.34 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.35 | Peak · Load 21 width 32 · 1.6.2.35 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.36 | Peak · Load 22 width 32 · 1.6.2.36 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.37 | Peak · Load 23 width 32 · 1.6.2.37 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.38 | Peak · Load 24 width 32 · 1.6.2.38 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.1.39 | Peak · Load 25 width 32 · 1.6.2.39 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 9.8 GB · C | redo |
| 12.5.1.1.40 | Peak · Load 26 width 32 · 1.6.2.40 | 12.5.1.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 10.0 GB · C | redo |
| 12.5.1.2 | Peak · Cell guard bundles | 12.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 8.8 GB · C | redo |
| 12.5.1.2.1 | Peak · Load 6 width 16 · 1.6.2.1 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6,886,457,344 B · R 2/3 | redo |
| 12.5.1.2.2 | Peak · Load 7 width 16 · 1.6.2.2 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.9 GB · C | redo |
| 12.5.1.2.3 | Peak · Load 8 width 16 · 1.6.2.3 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 8.8 GB · C | redo |
| 12.5.1.2.4 | Peak · Load 9 width 16 · 1.6.2.4 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.5 | Peak · Load 10 width 16 · 1.6.2.5 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 8,098,512,896 B · R 1/1 | redo |
| 12.5.1.2.6 | Peak · Load 11 width 16 · 1.6.2.6 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.7 | Peak · Load 12 width 16 · 1.6.2.7 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.7 GB · C | redo |
| 12.5.1.2.8 | Peak · Load 13 width 16 · 1.6.2.8 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.6 GB · C | redo |
| 12.5.1.2.9 | Peak · Load 14 width 16 · 1.6.2.9 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.7 GB · C | redo |
| 12.5.1.2.10 | Peak · Load 15 width 16 · 1.6.2.10 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.4 GB · C | redo |
| 12.5.1.2.11 | Peak · Load 16 width 16 · 1.6.2.11 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.12 | Peak · Load 17 width 16 · 1.6.2.12 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.13 | Peak · Load 18 width 16 · 1.6.2.13 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.6 GB · C | redo |
| 12.5.1.2.14 | Peak · Load 19 width 16 · 1.6.2.14 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.2 GB · C | redo |
| 12.5.1.2.15 | Peak · Load 20 width 16 · 1.6.2.15 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.16 | Peak · Load 21 width 16 · 1.6.2.16 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.17 | Peak · Load 22 width 16 · 1.6.2.17 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.18 | Peak · Load 23 width 16 · 1.6.2.18 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.3 GB · C | redo |
| 12.5.1.2.19 | Peak · Load 24 width 16 · 1.6.2.19 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.7 GB · C | redo |
| 12.5.1.2.20 | Peak · Load 25 width 16 · 1.6.2.20 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.21 | Peak · Load 26 width 16 · 1.6.2.21 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.7 GB · C | redo |
| 12.5.1.2.22 | Peak · Load 27 width 16 · 1.6.2.22 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.7 GB · C | redo |
| 12.5.1.2.23 | Peak · Load 9 width 32 · 1.6.2.23 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.6 GB · C | redo |
| 12.5.1.2.24 | Peak · Load 10 width 32 · 1.6.2.24 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7,857,848,320 B · R 1/1 | redo |
| 12.5.1.2.25 | Peak · Load 11 width 32 · 1.6.2.25 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.26 | Peak · Load 12 width 32 · 1.6.2.26 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.27 | Peak · Load 13 width 32 · 1.6.2.27 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.6 GB · C | redo |
| 12.5.1.2.28 | Peak · Load 14 width 32 · 1.6.2.28 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.29 | Peak · Load 15 width 32 · 1.6.2.29 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.30 | Peak · Load 16 width 32 · 1.6.2.30 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.31 | Peak · Load 17 width 32 · 1.6.2.31 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.32 | Peak · Load 18 width 32 · 1.6.2.32 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.6 GB · C | redo |
| 12.5.1.2.33 | Peak · Load 19 width 32 · 1.6.2.33 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.34 | Peak · Load 20 width 32 · 1.6.2.34 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.35 | Peak · Load 21 width 32 · 1.6.2.35 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.4 GB · C | redo |
| 12.5.1.2.36 | Peak · Load 22 width 32 · 1.6.2.36 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.7 GB · C | redo |
| 12.5.1.2.37 | Peak · Load 23 width 32 · 1.6.2.37 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.38 | Peak · Load 24 width 32 · 1.6.2.38 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.7 GB · C | redo |
| 12.5.1.2.39 | Peak · Load 25 width 32 · 1.6.2.39 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.2.40 | Peak · Load 26 width 32 · 1.6.2.40 guard | 12.5.1.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7.5 GB · C | redo |
| 12.5.1.3 | Peak · Shared GBankQ banks | 12.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.1 | Peak · Shared bank for load 7 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.2 | Peak · Shared bank for load 8 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.3 | Peak · Shared bank for load 9 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.4 | Peak · Shared bank for load 10 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6,884,196,352 B · R 3/3 | redo |
| 12.5.1.3.5 | Peak · Shared bank for load 11 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.6 | Peak · Shared bank for load 12 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.7 | Peak · Shared bank for load 13 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.8 | Peak · Shared bank for load 14 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.9 | Peak · Shared bank for load 15 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.10 | Peak · Shared bank for load 16 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.11 | Peak · Shared bank for load 17 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.12 | Peak · Shared bank for load 18 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.13 | Peak · Shared bank for load 19 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.14 | Peak · Shared bank for load 20 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.15 | Peak · Shared bank for load 21 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.16 | Peak · Shared bank for load 22 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.17 | Peak · Shared bank for load 23 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.18 | Peak · Shared bank for load 24 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.19 | Peak · Shared bank for load 25 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.20 | Peak · Shared bank for load 26 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.3.21 | Peak · Shared bank for load 27 | 12.5.1.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.1.4 | Peak · Scalar checks | 12.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 15.8 GB · C incl. failure | redesign |
| 12.5.1.5 | Peak · Rank certificates and bridges | 12.5.1 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.1.6 | Peak · FullLow and EBank | 12.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 11.5 GB · C | redesign |
| 12.5.1.7 | Peak · Dispatch and shared Product lemmas | 12.5.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.5 GB · C | redo |
| 12.5.2 | Peak · Heavy bills | 12.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` | 10 GiB per process | not measured | redo |
| 12.5.2.1 | Peak · H3 | 12.5.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` · HeavyGateEstimate2752 at `756a6b068` · HeavyLeanPlan2752 `9b010da33` 3.59 GiB proxy before overhead | 10 GiB per process | not measured | redesign |
| 12.5.2.2 | Peak · H2m | 12.5.2 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` | 10 GiB per process | not measured | redo |
| 12.5.2.3 | Peak · H2 | 12.5.2 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` · 6.6 GB cached front component | 10 GiB per process | not measured | redo |
| 12.5.2.4 | Peak · H1 | 12.5.2 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · HeavyResourceChecks2752 at `1dd482577` | 10 GiB per process | not measured | redo |
| 12.5.3 | Peak · Reader and comparisons | 12.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.5 GB · C | redo |
| 12.5.3.1 | Peak · Physical cache and menu | 12.5.3 | 2 | astra-w19 | low | S | [Resource ledger](ResourceLedger2752.md) · R split below, charged once | 10 GiB per process | 6,438,633,472 B · R 20/90 | redo |
| 12.5.3.1.1 | Peak · SignMenu · legacy signer menu | 12.5.3.1 | 2 | astra-w19 | med | S | [Resource ledger](ResourceLedger2752.md) · ReaderPhysicalEstimate2752 at `95cbbf0fd` | shared with sibling under 12.5.3.1 | 6,438,633,472 B · R 20/37 | redo |
| 12.5.3.1.2 | Peak · ReaderPhysical, ReaderOwner and ReaderMenu | 12.5.3.1 | 1 | astra-w19 | med | S | [Resource ledger](ResourceLedger2752.md) · ReaderPhysicalEstimate2752 at `95cbbf0fd` | shared with sibling under 12.5.3.1 | not measured · R 0/53 | redo |
| 12.5.3.2 | Peak · Measure and lookup | 12.5.3 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.3.3 | Peak · Nonce and release | 12.5.3 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.3.4 | Peak · Payment and ring read | 12.5.3 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.3.5 | Peak · Grid, comparisons and assembly | 12.5.3 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.5 GB · C | redo |
| 12.5.4 | Peak · Retained bill | 12.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.4.1 | Peak · Direct cases | 12.5.4 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.4.2 | Peak · Walk cases | 12.5.4 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.5 | Peak · Interior bill | 12.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` · 314,376,832 B dense payload | 10 GiB per process | not measured | redo |
| 12.5.5.1 | Peak · First profiles | 12.5.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` | 10 GiB per process | not measured | redo |
| 12.5.5.2 | Peak · Ordinary transitions | 12.5.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` | 10 GiB per process | not measured | redo |
| 12.5.5.3 | Peak · History, tags and readout | 12.5.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · LowBillDimensions2752 at `0c7ff8993` | 10 GiB per process | not measured | redo |
| 12.5.6 | Peak · Late bill | 12.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · 6,112 MiB isolated sample | 10 GiB per process | not measured | redo |
| 12.5.6.1 | Peak · Direct | 12.5.6 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · 6,112 MiB pooled sample | 10 GiB per process | not measured | redo |
| 12.5.6.2 | Peak · Incomplete | 12.5.6 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.6.3 | Peak · WalkGuardGrid and totals | 12.5.6 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.7 | Peak · Signer | 12.5 | 2 | astra-w23 | low | S | SignerCensusEstimates2752 · bramcohen/w2-a5-census `7d9904a83` | 10 GiB per process | 7,747,715,072 B RSS · 606 matched · SignerCensusEstimates2752 | redo |
| 12.5.7.1 | Peak · A5 and lower builders | 12.5.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6,543,245,312 B · R 20/444 | redo |
| 12.5.7.2 | Peak · Cap and owner walk | 12.5.7 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 7,131,152,384 B · R 38/300 | redo |
| 12.5.7.3 | Peak · Issue wire and signer closure | 12.5.7 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.8 | Peak · Image, keygen and verifier | 12.5 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.8.1 | Peak · Image and switch | 12.5.8 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.8.2 | Peak · Keygen | 12.5.8 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.8.3 | Peak · Verifier | 12.5.8 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.9 | Peak · Shared infrastructure and final assembly | 12.5 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 11.6 GB · C | redesign |
| 12.5.9.1 | Peak · Aligned cell applications | 12.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.1 | Peak · Aligned load 1, width 16 · 1.6.6.1 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.2 | Peak · Aligned load 2, width 16 · 1.6.6.2 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.3 | Peak · Aligned load 3, width 16 · 1.6.6.3 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.4 | Peak · Aligned load 4, width 16 · 1.6.6.4 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.5 | Peak · Aligned load 5, width 16 · 1.6.6.5 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.6 | Peak · Aligned load 28, width 16 · 1.6.6.6 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.7 | Peak · Aligned load 1, width 32 · 1.6.6.7 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.8 | Peak · Aligned load 2, width 32 · 1.6.6.8 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.9 | Peak · Aligned load 3, width 32 · 1.6.6.9 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.10 | Peak · Aligned load 4, width 32 · 1.6.6.10 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.11 | Peak · Aligned load 5, width 32 · 1.6.6.11 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.12 | Peak · Aligned load 6, width 32 · 1.6.6.12 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.13 | Peak · Aligned load 7, width 32 · 1.6.6.13 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.14 | Peak · Aligned load 8, width 32 · 1.6.6.14 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.15 | Peak · Aligned load 27, width 32 · 1.6.6.15 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.16 | Peak · Aligned load 28, width 32 · 1.6.6.16 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.17 | Peak · Aligned load 1, width 64 · 1.6.6.17 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.18 | Peak · Aligned load 2, width 64 · 1.6.6.18 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.19 | Peak · Aligned load 3, width 64 · 1.6.6.19 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.20 | Peak · Aligned load 4, width 64 · 1.6.6.20 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.21 | Peak · Aligned load 5, width 64 · 1.6.6.21 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.22 | Peak · Aligned load 6, width 64 · 1.6.6.22 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.23 | Peak · Aligned load 7, width 64 · 1.6.6.23 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.24 | Peak · Aligned load 8, width 64 · 1.6.6.24 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.25 | Peak · Aligned load 9, width 64 · 1.6.6.25 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.26 | Peak · Aligned load 10, width 64 · 1.6.6.26 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.27 | Peak · Aligned load 11, width 64 · 1.6.6.27 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.28 | Peak · Aligned load 12, width 64 · 1.6.6.28 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.29 | Peak · Aligned load 13, width 64 · 1.6.6.29 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.30 | Peak · Aligned load 14, width 64 · 1.6.6.30 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.31 | Peak · Aligned load 15, width 64 · 1.6.6.31 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.32 | Peak · Aligned load 16, width 64 · 1.6.6.32 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.33 | Peak · Aligned load 17, width 64 · 1.6.6.33 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.34 | Peak · Aligned load 18, width 64 · 1.6.6.34 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.35 | Peak · Aligned load 19, width 64 · 1.6.6.35 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.36 | Peak · Aligned load 20, width 64 · 1.6.6.36 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.37 | Peak · Aligned load 21, width 64 · 1.6.6.37 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.38 | Peak · Aligned load 22, width 64 · 1.6.6.38 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.39 | Peak · Aligned load 23, width 64 · 1.6.6.39 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.40 | Peak · Aligned load 24, width 64 · 1.6.6.40 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.41 | Peak · Aligned load 25, width 64 · 1.6.6.41 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.42 | Peak · Aligned load 26, width 64 · 1.6.6.42 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.43 | Peak · Aligned load 27, width 64 · 1.6.6.43 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.1.44 | Peak · Aligned load 28, width 64 · 1.6.6.44 | 12.5.9.1 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) · S model, 0 separate processes | 10 GiB per process | not measured | redo |
| 12.5.9.2 | Peak · Quiet and guard infrastructure | 12.5.9 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.9.3 | Peak · Rim arithmetic | 12.5.9 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.9.4 | Peak · Chain outside Product | 12.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 11.6 GB · C | redesign |
| 12.5.9.5 | Peak · Paired and ordinary | 12.5.9 | 1 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | not measured | redo |
| 12.5.9.6 | Peak · Other FinalP and columns | 12.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.9.7 | Peak · Transport and outside | 12.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
| 12.5.9.8 | Peak · Shared dependencies and remaining roots | 12.5.9 | 2 | astra-w23 | low | S | [Resource ledger](ResourceLedger2752.md) | 10 GiB per process | 6.4 GB · C | redo |
