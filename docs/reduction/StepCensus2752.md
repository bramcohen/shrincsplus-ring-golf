# Proof steps for security at 2,752 bytes

**2594 steps** on the route from the fixed image to an unconditional security theorem and the three resource checks.

| Stage | Evidence | Steps |
|---|---|---:|
| 0 | Unresolved stub | 511 |
| 1 | Approach known | 238 |
| 2 | Estimate or numbers checked | 200 |
| 3 | Paper written | 218 |
| 4 | Paper audited | 73 |
| 5 | Lean written | 640 |
| 6 | Lean validated on main | 714 |

| Risk of restatement | Steps |
|---|---:|
| low | 1394 |
| med | 986 |
| high | 214 |

## Coverage by section

The last column counts rows at stages 1 through 5 with no children. These require review for a direct computation, a published reference or further premises. Stage 0 stubs are counted separately.

| Section | Steps | Stubs | Written (5) | Validated (6) | High risk | Terminal at 1–5 |
|---|---:|---:|---:|---:|---:|---:|
| 0. Scope | 1 | 0 | 0 | 0 | 1 | 0 |
| 1. Security and its inputs | 682 | 214 | 7 | 430 | 32 | 0 |
| 2. Physical cache and menu | 286 | 28 | 185 | 0 | 26 | 172 |
| 3. Heavy bill | 402 | 14 | 151 | 18 | 29 | 286 |
| 4. Measure and lookup | 14 | 9 | 0 | 0 | 1 | 0 |
| 5. Nonce, injection and verifier release | 390 | 117 | 221 | 3 | 40 | 177 |
| 6. Retained, interior and late bills | 661 | 26 | 65 | 263 | 46 | 284 |
| 7. Image and signer | 10 | 6 | 0 | 0 | 1 | 0 |
| 8. Payment and ring read | 10 | 6 | 0 | 0 | 1 | 0 |
| 9. Comparisons between trials | 67 | 48 | 1 | 0 | 37 | 3 |
| 10. Source size | 29 | 17 | 6 | 0 | 0 | 0 |
| 11. Checking time | 26 | 16 | 2 | 0 | 0 | 0 |
| 12. Peak memory | 16 | 10 | 2 | 0 | 0 | 0 |


## Reading the census

The baseline is main at `9b5586cc3`. [SecurityClose2752](../../src/SecurityClose2752.lean)
still takes R, hM1, hH1 and hkg. The goal in row 1 supplies them all.
[SecurityBands2752](../../src/SecurityBands2752.lean) supplies the keygen
floor and selects the retained, joint and late inputs. The image switch
is a prerequisite to using the signer witnesses on that target.

Each row counts one statement or one required input. Its stage tracks
that statement alone. A validated implication can still have unsupplied
premises. An unresolved terminal row marks work to investigate. Only a
validated theorem, a published reference or a direct computation closes a
branch. This first pass includes provisional sections until the named
owners supply their detailed rows. Shared inputs are listed at their
consumer interfaces and their construction is grouped by supplier.

The parent column records consumption, including edges across sections.
Size estimates the remaining paper work. S is under one page, M is one
to three pages, and L is more than three. Risk concerns the truth of a
statement as written, independently of how long validation might take.

The reader inputs follow [physicalReader](../../src/Uniform2752ReaderPhysical.lean),
[Reader2752](../../src/Uniform2752SecurityImages2752.lean),
[gridBounds_of_gates_pop](../../src/ReaderPopulation2752.lean) and
[ReaderGateOff](../../src/ReaderGateOff2752.lean). The R2 comparison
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
The hU premise of [ReaderGateOff](../../src/ReaderGateOff2752.lean)
only asks for a word at a member of U.cells satisfying U.Presc.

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

## Measurement baseline

The two-root source projection through `b2cc1eb15` was 65,485,684
bytes, 31,931,252 above 32 MiB before later changes. It includes proposed
redirects. The stopped capsplit3 run is a partial baseline. Its 110 timed
ChainBins modules account for 14,602 serial seconds. The revised static
graph at `a647c8cea` excludes those 110 while retaining 38 other ChainBins
modules. The scalar split and folded check at `6263f64d0` require queue
validation. The earlier C failure and E abort occurred near the local
16,000 MiB limit. Neither establishes a successful contest run.

## Supplier revisions

* Section 2 uses astra-w19 `ReaderPhysicalCensus2752.md` at `ba9a29c00c084569764b8aa96aa4dbf5262a762b`.
* Section 3 uses astra-w20 `HeavyStepCensus2752.md` at `0a2b24b7d344d1e1dbbec0b8fad7afe566da40f3`.
* Section 5 uses astra-w22 `NonceCensus2752.md` at `16bdc03017977faa4b3db4859452d9187b89bfe6`.
* Section 6 uses astra-w17 `LowBillCensus2752.md` at `20cfc98a02fbbb23d80f6a862c3227086c4a8af7`.

## 0. Scope

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 0 | Accept one fixed 2,752-byte image and its closed security proof under all three resource limits | — | 1 | astra-w23 | high | L |

## 1. Security and its inputs

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 1 | Supply Alias29.U2752.images2752_security with no remaining named inputs | 0 | 1 | astra-w23 | high | L |
| 1.1 | R — construct Reader2752 a Q uniformly for every admissible adversary and budget | 1 | 1 | astra-w23 | high | L |
| 1.1.1 | Instantiate the physicalReader binder list with one record, tag space and grid | 1.1 | 5 | astra-w23 | med | M |
| 1.1.1.1 | low — introduce 380724 ≤ Q | 1.1.1 | 0 | astra-w23 | low | S |
| 1.1.1.2 | hi — introduce Q−2 ≤ 2^127 | 1.1.1 | 0 | astra-w23 | low | S |
| 1.1.1.3 | Dm — fix one finite domain for the adversary, machine and replacements | 1.1.1 | 1 | astra-w23 | med | M |
| 1.1.1.3.1 | domain or hDm — show runDomain2752 a ⊆ Dm | 1.1.1.3 | 0 | astra-w23 | med | M |
| 1.1.1.3.2 | sites — include the retained machine queries | 1.1.1.3 | 0 | astra-w23 | med | M |
| 1.1.1.3.3 | covers — certify the retained-transfer coverage | 1.1.1.3 | 0 | astra-w23 | med | M |
| 1.1.1.3.4 | Relate logDomain to the final image domain | 1.1.1.3 | 0 | astra-w23 | med | M |
| 1.1.1.4 | Rows — install Ut, Us, Ub and Uo in a single layoutDeep Dm | 1.1.1 | 1 | astra-w23 | high | L |
| 1.1.1.4.1 | Ut — freeze the top row without reading the exterior raw table | 1.1.1.4 | 1 | astra-w23 | med | M |
| 1.1.1.4.1.1 | E — choose the retained input type | 1.1.1.4.1 | 0 | astra-w23 | med | M |
| 1.1.1.4.1.2 | enabled — define the activation predicate | 1.1.1.4.1 | 0 | astra-w23 | med | M |
| 1.1.1.4.1.3 | e — define the input record | 1.1.1.4.1 | 0 | astra-w23 | med | M |
| 1.1.1.4.1.4 | zeros — define completed-zero witnesses | 1.1.1.4.1 | 0 | astra-w23 | med | M |
| 1.1.1.4.1.5 | enabled_hi — agreement on Hi preserves activation | 1.1.1.4.1 | 0 | astra-w23 | med | M |
| 1.1.1.4.1.6 | e_hi — agreement on Hi preserves the input record | 1.1.1.4.1 | 0 | astra-w23 | med | M |
| 1.1.1.4.2 | Us — freeze the suffix row without reading the exterior raw table | 1.1.1.4 | 1 | astra-w23 | med | M |
| 1.1.1.4.2.1 | E — choose the retained input type | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.2 | enabled — define the activation predicate | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.3 | e — define the input record | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.4 | zeros — define completed-zero witnesses | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.5 | enabled_hi — agreement on Hi preserves activation | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.6 | e_hi — agreement on Hi preserves the input record | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.3 | Ub — freeze the branch row without reading the exterior raw table | 1.1.1.4 | 1 | astra-w23 | med | M |
| 1.1.1.4.3.1 | E — choose the retained input type | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.2 | enabled — define the activation predicate | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.3 | e — define the input record | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.4 | zeros — define completed-zero witnesses | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.5 | enabled_hi — agreement on Hi preserves activation | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.6 | e_hi — agreement on Hi preserves the input record | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.4 | Uo — freeze the owner row without reading the exterior raw table | 1.1.1.4 | 1 | astra-w23 | med | M |
| 1.1.1.4.4.1 | T — choose the owner input type | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.2 | N — choose the neighbour record type | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.3 | t — freeze owner inputs | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.4 | nb — extract leaf-neighbour data | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.5 | exitOne — specify the first finite return of one | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.6 | t_hi — equality on upperHiLeaf preserves inputs | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.7 | nb_F — leaf-fibre agreement preserves neighbours | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.5 | ft — prove UpperFacts for each top replacement at level 3 | 1.1.1 | 1 | astra-w23 | high | L |
| 1.1.1.5.1 | sp — split the row draw into independent parts | 1.1.1.5 | 0 | astra-w23 | med | M |
| 1.1.1.5.2 | short — specify the insufficient-draw event | 1.1.1.5 | 0 | astra-w23 | med | M |
| 1.1.1.5.3 | pairs — inject the offers on every nonshort prefix | 1.1.1.5 | 0 | astra-w23 | med | M |
| 1.1.1.5.4 | carry — select a valid newCT index | 1.1.1.5 | 0 | astra-w23 | med | M |
| 1.1.1.5.5 | loss — bound the short probability by the level allowance | 1.1.1.5 | 0 | astra-w23 | med | M |
| 1.1.1.5.6 | issue — every nonshort nonexhausted replacement has the required upper witness | 1.1.1.5 | 0 | astra-w23 | med | M |
| 1.1.1.5.7 | R2 — compare the old-width prefix and retained prefix only at actually shared indices | 1.1.1.5 | 3 | astra-w23 | med | M |
| 1.1.1.5.7.1 | Bound addresses before the old cap | 1.1.1.5.7 | 0 | astra-w23 | med | M |
| 1.1.1.5.7.2 | Route the overhang through the explicit exhaustion alternative | 1.1.1.5.7 | 0 | astra-w23 | med | M |
| 1.1.1.6 | fs — prove UpperFacts for each suffix replacement at level 2 | 1.1.1 | 1 | astra-w23 | high | L |
| 1.1.1.6.1 | sp — split the row draw into independent parts | 1.1.1.6 | 0 | astra-w23 | med | M |
| 1.1.1.6.2 | short — specify the insufficient-draw event | 1.1.1.6 | 0 | astra-w23 | med | M |
| 1.1.1.6.3 | pairs — inject the offers on every nonshort prefix | 1.1.1.6 | 0 | astra-w23 | med | M |
| 1.1.1.6.4 | carry — select a valid newCT index | 1.1.1.6 | 0 | astra-w23 | med | M |
| 1.1.1.6.5 | loss — bound the short probability by the level allowance | 1.1.1.6 | 0 | astra-w23 | med | M |
| 1.1.1.6.6 | issue — every nonshort nonexhausted replacement has the required upper witness | 1.1.1.6 | 0 | astra-w23 | med | M |
| 1.1.1.6.7 | R2 — compare the old-width prefix and retained prefix only at actually shared indices | 1.1.1.6 | 3 | astra-w23 | med | M |
| 1.1.1.6.7.1 | Bound addresses before the old cap | 1.1.1.6.7 | 0 | astra-w23 | med | M |
| 1.1.1.6.7.2 | Route the overhang through the explicit exhaustion alternative | 1.1.1.6.7 | 0 | astra-w23 | med | M |
| 1.1.1.7 | fb — prove UpperFacts for each branch replacement at level 1 | 1.1.1 | 1 | astra-w23 | high | L |
| 1.1.1.7.1 | sp — split the row draw into independent parts | 1.1.1.7 | 0 | astra-w23 | med | M |
| 1.1.1.7.2 | short — specify the insufficient-draw event | 1.1.1.7 | 0 | astra-w23 | med | M |
| 1.1.1.7.3 | pairs — inject the offers on every nonshort prefix | 1.1.1.7 | 0 | astra-w23 | med | M |
| 1.1.1.7.4 | carry — select a valid newCT index | 1.1.1.7 | 0 | astra-w23 | med | M |
| 1.1.1.7.5 | loss — bound the short probability by the level allowance | 1.1.1.7 | 0 | astra-w23 | med | M |
| 1.1.1.7.6 | issue — every nonshort nonexhausted replacement has the required upper witness | 1.1.1.7 | 0 | astra-w23 | med | M |
| 1.1.1.7.7 | R2 — compare the old-width prefix and retained prefix only at actually shared indices | 1.1.1.7 | 3 | astra-w23 | med | M |
| 1.1.1.7.7.1 | Bound addresses before the old cap | 1.1.1.7.7 | 0 | astra-w23 | med | M |
| 1.1.1.7.7.2 | Route the overhang through the explicit exhaustion alternative | 1.1.1.7.7 | 0 | astra-w23 | med | M |
| 1.1.1.8 | fo — prove OwnerFacts for each owner replacement at level 0 | 1.1.1 | 1 | astra-w23 | high | L |
| 1.1.1.8.1 | sp — split the row draw into independent parts | 1.1.1.8 | 0 | astra-w23 | med | M |
| 1.1.1.8.2 | short — specify the insufficient-draw event | 1.1.1.8 | 0 | astra-w23 | med | M |
| 1.1.1.8.3 | pairs — inject the offers on every nonshort prefix | 1.1.1.8 | 0 | astra-w23 | med | M |
| 1.1.1.8.4 | carry — select a valid newCT index | 1.1.1.8 | 0 | astra-w23 | med | M |
| 1.1.1.8.5 | loss — bound the short probability by the level allowance | 1.1.1.8 | 0 | astra-w23 | med | M |
| 1.1.1.8.6 | issue — every nonshort nonexhausted replacement yields the installed exitOne result | 1.1.1.8 | 0 | astra-w23 | med | M |
| 1.1.1.8.7 | R2 — compare the old-width prefix and retained prefix only at actually shared indices | 1.1.1.8 | 3 | astra-w23 | med | M |
| 1.1.1.8.7.1 | Bound addresses before the old cap | 1.1.1.8.7 | 0 | astra-w23 | med | M |
| 1.1.1.8.7.2 | Route the overhang through the explicit exhaustion alternative | 1.1.1.8.7 | 0 | astra-w23 | med | M |
| 1.1.1.9 | rows — construct RowsPremise on the four installed predicates | 1.1.1 | 1 | astra-w23 | med | M |
| 1.1.1.9.1 | B₀ — choose a common record space | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.2 | record — define the joint observation | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.3 | bt — decode the top predicate | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.4 | bs — decode the suffix predicate | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.5 | bb — decode the branch predicate | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.6 | bo — decode the owner predicate | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.7 | rec_top — prove top equivalence | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.8 | rec_suffix — prove suffix equivalence | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.9 | rec_branch — prove branch equivalence | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.10 | rec_owner — prove owner equivalence | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.11 | B — choose the coupling witness space | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.12 | keep — project the retained record | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.13 | joint — construct the probability law | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.14 | joint_fst — identify its first marginal with avgKeys nu (Experiment.original Dm) | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.9.15 | rec_keep — recover the record on support | 1.1.1.9 | 0 | astra-w23 | med | M |
| 1.1.1.10 | fact — factor all rows through the same κ and a representative secret | 1.1.1 | 1 | astra-w23 | med | M |
| 1.1.1.10.1 | K — choose the key-record type | 1.1.1.10 | 0 | astra-w23 | med | M |
| 1.1.1.10.2 | κ or keyRec — define the key observation | 1.1.1.10 | 0 | astra-w23 | med | M |
| 1.1.1.10.3 | rep — choose a representative for each record | 1.1.1.10 | 0 | astra-w23 | med | M |
| 1.1.1.10.4 | top — the top function factors through rep | 1.1.1.10 | 0 | astra-w23 | med | M |
| 1.1.1.10.5 | suffix — the suffix function factors through rep | 1.1.1.10 | 0 | astra-w23 | med | M |
| 1.1.1.10.6 | branch — the branch function factors through rep | 1.1.1.10 | 0 | astra-w23 | med | M |
| 1.1.1.10.7 | owner — the owner function factors through rep | 1.1.1.10 | 0 | astra-w23 | med | M |
| 1.1.1.10.8 | Bx — fix the private fine-record type | 1.1.1.10 | 0 | astra-w23 | med | M |
| 1.1.1.10.9 | recMap — prove the required RecordMap using the same κ | 1.1.1.10 | 0 | astra-w23 | med | M |
| 1.1.1.11 | R4 — use one tag law for failures, grid and physical reader | 1.1.1 | 1 | astra-w21 | high | L |
| 1.1.1.11.1 | Z — choose a finite tag index | 1.1.1.11 | 0 | astra-w21 | med | M |
| 1.1.1.11.2 | T — install the joint tag law | 1.1.1.11 | 0 | astra-w21 | med | M |
| 1.1.1.11.3 | rep — represent avgKeys nu (Experiment.original Dm) | 1.1.1.11 | 0 | astra-w21 | med | M |
| 1.1.1.11.4 | hu — live tags are usable | 1.1.1.11 | 0 | astra-w21 | med | M |
| 1.1.1.11.5 | full — positive usable mass implies live | 1.1.1.11 | 0 | astra-w21 | med | M |
| 1.1.1.11.6 | F — identify productFail on L2752 and the installed W2752 | 1.1.1.11 | 0 | astra-w21 | med | M |
| 1.1.1.12 | panels — build a PhysicalTag on every live tag and instantiate slots | 1.1.1 | 1 | astra-w19 | med | M |
| 1.1.1.12.1 | v — choose a scan | 1.1.1.12 | 0 | astra-w19 | med | M |
| 1.1.1.12.2 | quiet — its other branch is pure false | 1.1.1.12 | 0 | astra-w19 | med | M |
| 1.1.1.12.3 | panel — instantiate the physical panel | 1.1.1.12 | 0 | astra-w19 | med | M |
| 1.1.1.12.4 | x — install coordinate labels | 1.1.1.12 | 0 | astra-w19 | med | M |
| 1.1.1.12.5 | cls — give the classifier | 1.1.1.12 | 0 | astra-w19 | med | M |
| 1.1.1.12.6 | coins — specify the coins | 1.1.1.12 | 0 | astra-w19 | med | M |
| 1.1.1.12.7 | pk — identify the public key | 1.1.1.12 | 0 | astra-w19 | med | M |
| 1.1.1.12.8 | paid — prove each service is Four for every default | 1.1.1.12 | 0 | astra-w19 | med | M |
| 1.1.1.13 | bounds — construct GridBounds for every default b₀ via gridBounds_of_gates_pop | 1.1.1 | 5 | astra-w23 | high | L |
| 1.1.1.13.1 | Instantiate the shared population and grid parameters | 1.1.1.13 | 1 | astra-w21 | med | M |
| 1.1.1.13.1.1 | Ω₀ — choose the full finite exterior population | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.2 | Supply Fintype Ω₀ | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.3 | Supply Nonempty Ω₀ | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.4 | Us — identify the usable predicate | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.5 | X — fix the success observable | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.6 | fee — fix the charge function | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.7 | η — specify the signal event | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.8 | pg — identify the machine programs | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.9 | z — use slots for the same default b₀ | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.10 | Tg — identify the tags with T | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.11 | K₀ — choose the key space and DecidableEq | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.12 | Z₀ — choose the finite tag support | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.1.13 | V — choose the middle variable space | 1.1.1.13.1 | 0 | astra-w21 | med | S |
| 1.1.1.13.2 | R8b — establish normalization and the source estimate on this population | 1.1.1.13 | 1 | astra-w21 | high | M |
| 1.1.1.13.2.1 | count — count unusable points as lostMass F Tg times the population size | 1.1.1.13.2 | 0 | astra-w21 | high | M |
| 1.1.1.13.2.2 | source — dominate the grid mean of fee plus signal by the weighted sum of restAt | 1.1.1.13.2 | 0 | astra-w21 | high | M |
| 1.1.1.13.3 | R7 — construct the physical ReaderGateOff for every usable exterior and both key coordinates | 1.1.1.13 | 1 | astra-w23 | high | L |
| 1.1.1.13.3.1 | Δω — choose the common deep data | 1.1.1.13.3 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.2 | dω — fix the Q−6 service tape | 1.1.1.13.3 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.3 | tω — specify the raw player | 1.1.1.13.3 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.4 | xω — install its labels | 1.1.1.13.3 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.5 | G — instantiate the gate family | 1.1.1.13.3 | 1 | astra-w23 | high | M |
| 1.1.1.13.3.5.1 | Δ — specify the deep reader | 1.1.1.13.3.5 | 0 | astra-w23 | med | M |
| 1.1.1.13.3.5.2 | allSites — prove siteOK at every pair of indices | 1.1.1.13.3.5 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.5.3 | Q — give ring query data | 1.1.1.13.3.5 | 0 | w12 | med | M |
| 1.1.1.13.3.5.4 | zavail — specify availability at every history | 1.1.1.13.3.5 | 0 | w12 | med | M |
| 1.1.1.13.3.5.5 | M — install middle candidate data | 1.1.1.13.3.5 | 0 | astra-w19 | med | M |
| 1.1.1.13.3.5.6 | hid — specify hidden labels | 1.1.1.13.3.5 | 0 | astra-w19 | med | M |
| 1.1.1.13.3.5.7 | vs — prove variable labels are the selected ones | 1.1.1.13.3.5 | 0 | astra-w19 | med | M |
| 1.1.1.13.3.5.8 | fi — fixed half sources lie in the selected exclusions | 1.1.1.13.3.5 | 0 | astra-w19 | med | M |
| 1.1.1.13.3.5.9 | vo — each value avoids its exclusions | 1.1.1.13.3.5 | 0 | astra-w19 | med | M |
| 1.1.1.13.3.5.10 | un — prove uniqueness for matching candidates | 1.1.1.13.3.5 | 0 | astra-w19 | med | M |
| 1.1.1.13.3.5.11 | R — install recorded cells | 1.1.1.13.3.5 | 0 | w12 | med | M |
| 1.1.1.13.3.5.12 | U — install the upper cells | 1.1.1.13.3.5 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.5.13 | pl — every physical chain packet has the live operand | 1.1.1.13.3.5 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.5.14 | bg — choose the common background | 1.1.1.13.3.5 | 0 | astra-w23 | med | M |
| 1.1.1.13.3.5.15 | T — give the actual answer map | 1.1.1.13.3.5 | 0 | astra-w23 | med | M |
| 1.1.1.13.3.5.16 | T₀ — specify the reference answer map | 1.1.1.13.3.5 | 0 | astra-w23 | med | M |
| 1.1.1.13.3.5.17 | sk — install the key pair | 1.1.1.13.3.5 | 0 | astra-w23 | med | M |
| 1.1.1.13.3.5.18 | ho — the other-service function equals gateOther | 1.1.1.13.3.5 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.5.19 | hb — the deep background equals bg | 1.1.1.13.3.5 | 0 | astra-w23 | med | M |
| 1.1.1.13.3.5.20 | rs — every recorded cell satisfies Shape | 1.1.1.13.3.5 | 0 | w12 | med | M |
| 1.1.1.13.3.5.21 | us — every upper cell satisfies Shape | 1.1.1.13.3.5 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.5.22 | hN — outside N0 answers agree with T₀ | 1.1.1.13.3.5 | 0 | astra-w23 | med | M |
| 1.1.1.13.3.5.23 | hD — generated non-output non-seed cells read T₀ | 1.1.1.13.3.5 | 0 | astra-w23 | med | M |
| 1.1.1.13.3.5.24 | hQ — prescribed decoded queries read T₀ | 1.1.1.13.3.5 | 0 | w12 | med | M |
| 1.1.1.13.3.5.25 | cw — every matching middle candidate reads T₀ | 1.1.1.13.3.5 | 0 | astra-w19 | med | M |
| 1.1.1.13.3.5.26 | hR — every prescribed recorded cell reads T₀ | 1.1.1.13.3.5 | 0 | w12 | med | M |
| 1.1.1.13.3.5.27 | hU — every prescribed upper cell reads T₀ | 1.1.1.13.3.5 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.5.28 | Inst — define installed queries | 1.1.1.13.3.5 | 0 | astra-w23 | med | M |
| 1.1.1.13.3.5.29 | hT — other uninstalled queries agree with background | 1.1.1.13.3.5 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.5.30 | hI — every installed query was generated under sk | 1.1.1.13.3.5 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.6 | hΔ — prove every gate has the common deep data | 1.1.1.13.3 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.7 | hk — prove the secret is exactly key a s | 1.1.1.13.3 | 0 | astra-w23 | high | M |
| 1.1.1.13.4 | R9a — supply the installed path and its payment interface | 1.1.1.13 | 1 | w12 | high | L |
| 1.1.1.13.4.1 | Keep — define the retained event | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.4.2 | I — identify launches | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.4.3 | L — identify linked failures | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.4.4 | Active — mark the active visits | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.4.5 | Fits — define a fitting signing step | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.4.6 | x1 — prove X ≤ 1 everywhere | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.4.7 | hX — on usable points X ≤ ind Keep | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.4.8 | lastWriter — exclude Diff at each retained active signing visit | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.4.9 | fits — prove Fits on every required signing visit | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.4.10 | hIL — each exceptional launch implies I | 1.1.1.13.4 | 0 | w12 | med | M |
| 1.1.1.13.5 | R9b — discharge the verifier release interface | 1.1.1.13 | 1 | astra-w22 | high | L |
| 1.1.1.13.5.1 | P — fix the digest point | 1.1.1.13.5 | 0 | astra-w22 | med | M |
| 1.1.1.13.5.2 | y — give the answer parameter | 1.1.1.13.5 | 0 | astra-w22 | med | M |
| 1.1.1.13.5.3 | xsA — extract the answer list | 1.1.1.13.5 | 0 | astra-w22 | med | M |
| 1.1.1.13.5.4 | yA — extract the terminal answer | 1.1.1.13.5 | 0 | astra-w22 | med | M |
| 1.1.1.13.5.5 | so — produce StepsOff for every usable exterior and key pair | 1.1.1.13.5 | 0 | astra-w22 | med | M |
| 1.1.1.13.5.6 | signal — under synchronized histories the digest event implies η | 1.1.1.13.5 | 0 | astra-w22 | med | M |
| 1.1.1.13.6 | R9c — combine population launch, marker and linked estimates | 1.1.1.13 | 3 | astra-w22 | med | L |
| 1.1.1.13.6.1 | hI_pop — launch sum is bounded by the tail plus 119808 floorQ times total Kc | 1.1.1.13.6 | 0 | astra-w22 | med | M |
| 1.1.1.13.6.2 | hKb — bound markers per exterior by star, middle hits and the unusable correction | 1.1.1.13.6 | 0 | astra-w22 | med | M |
| 1.1.1.13.6.3 | hL_pop — linked sum costs at most population size times 6 (Q−6) floorQ² | 1.1.1.13.6 | 0 | astra-w22 | med | M |
| 1.1.1.13.7 | R10 — pay for the same gate data pointwise and on average | 1.1.1.13 | 1 | astra-w21 | high | L |
| 1.1.1.13.7.1 | D0 — choose the deep and query envelope | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.2 | M — choose the middle envelope | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.3 | A — choose the upper envelope | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.4 | H0 — define the deep payment | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.5 | Z — define the menu payment | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.6 | Hu — define the upper payment | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.7 | Kc — define the marker count | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.8 | star — choose the marker allowance | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.9 | Jx — bound the simulated transcript length | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.10 | hD0 — HitDQ indicator ≤ D0 | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.11 | hM — HitMid indicator ≤ M | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.12 | hA — HitUp indicator ≤ A | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.13 | hJ — charge the number of states to Jx | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.14 | d0 — D0 nonnegative | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.15 | m0 — M nonnegative | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.16 | a0 — A nonnegative | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.17 | z0 — Z nonnegative | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.18 | j0 — Jx nonnegative | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.19 | eD — total D0 ≤ total H0 | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.20 | eM — total M ≤ readerGamma times total Z | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.21 | eA — total A ≤ total Hu | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.7.22 | budget — floorQ Jx + H0 + readerGamma′ Z + Hu + floorQ star ≤ fee | 1.1.1.13.7 | 0 | astra-w21 | med | M |
| 1.1.1.13.8 | path — combine the gate implications and finite population totals | 1.1.1.13 | 5 | astra-w23 | low | S |
| 1.1.1.13.8.1 | Identify the states and service in installedPath2752_gates_pop | 1.1.1.13.8 | 0 | astra-w23 | low | S |
| 1.1.1.13.8.2 | Check the normalized path inequality is precisely GridBounds.path | 1.1.1.13.8 | 0 | astra-w23 | low | S |
| 1.1.1.14 | transfer — bound logWin by FAILURE plus castQ biasFactor times castQ (gridMean X) | 1.1.1 | 1 | astra-w23 | high | L |
| 1.1.1.14.1 | Identify win with logWin at the capped image | 1.1.1.14 | 0 | astra-w23 | med | M |
| 1.1.1.14.2 | Apply the domain coverage to the retained execution | 1.1.1.14 | 0 | astra-w23 | med | M |
| 1.1.1.14.3 | Transport the joint observation to X under the identical law | 1.1.1.14 | 0 | astra-w23 | med | M |
| 1.1.1.14.4 | Check that the single FAILURE payment suffices | 1.1.1.14 | 0 | astra-w23 | med | M |
| 1.1.2 | Close Reader2752 fields after preparedReader and the image transport | 1.1 | 5 | astra-w23 | low | S |
| 1.1.2.1 | Msg — fix the message type | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.2 | C — fix the coin type | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.3 | fMsg — supply Fintype Msg | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.4 | dMsg — supply DecidableEq Msg | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.5 | fC — supply Fintype C | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.6 | coin — instantiate the conditional coin law | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.7 | v — instantiate the scan input | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.8 | adv — instantiate the digest adversary | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.9 | amount — identify the nonnegative charge | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.10 | cmp — obtain Comparison at point2752 | 1.1.2 | 0 | astra-w23 | low | S |
| 1.1.2.11 | top — bound win by the scaled expected amount | 1.1.2 | 0 | astra-w23 | low | S |
| 1.2 | hM1 — 10⁶ (5713/4002) tableCost repairRate ≤ 10375 | 1 | 5 | astra-w23 | med | L |
| 1.3 | hH1 — 10⁶ largeBill coreHeavy ≤ 71358/100 | 1 | 5 | astra-w23 | med | L |
| 1.4 | hkg — KeygenFloor.hkg gives 380724 ≤ calls for every h and sk | 1 | 6 | astra-w23 | low | S |
| 1.4.1 | KeygenFloor.keygen_prefix accounts for the calls in the key generation prefix | 1.4 | 6 | astra-w23 | low | S |
| 1.4.1.1 | KeygenFloor.treeSeg accounts for the calls in the tree traversal from the prologue | 1.4.1 | 6 | astra-w23 | low | S |
| 1.4.1.1.1 | KeygenFloor.partSeg accounts for the calls in the tree part for group g | 1.4.1.1 | 6 | astra-w23 | low | S |
| 1.4.1.1.1.1 | KeygenFloor.groupSeg accounts for the calls in the single group starting at coefficient entry | 1.4.1.1.1 | 6 | astra-w23 | low | S |
| 1.4.1.1.1.1.1 | KeygenFloor.leavesSeg accounts for the calls in the remaining leaf sequence | 1.4.1.1.1.1 | 6 | astra-w23 | low | S |
| 1.4.1.1.1.1.1.1 | KeygenFloor.leafSeg accounts for the calls in the one leaf from entry | 1.4.1.1.1.1.1 | 6 | astra-w23 | low | S |
| 1.4.1.1.1.1.1.1.1 | KeygenFloor.allChainsSeg accounts for the calls in the sequence of bounded chains | 1.4.1.1.1.1.1.1 | 6 | astra-w23 | low | S |
| 1.4.1.1.1.1.1.1.1.1 | KeygenFloor.chainOne accounts for the calls in the one positive chain | 1.4.1.1.1.1.1.1.1 | 6 | astra-w23 | low | S |
| 1.4.1.1.1.1.1.1.1.1.1 | KeygenFloor.chainSeg accounts for the calls in the chain segment | 1.4.1.1.1.1.1.1.1.1 | 6 | astra-w23 | low | S |
| 1.5 | Identify the exact image used by every physical witness with the security target | 1 | 1 | astra-w23 | med | M |
| 1.6 | X0 — specialize Narrow.security_images2752_rankStep on the same images | 1 | 5 | astra-w23 | low | S |
| 1.6.1 | RankStepHoldsNarrow instantiated by RankSlicesAll | 1.6 | 6 | astra-w23 | low | S |
| 1.6.1.1 | RankCert.sliceK_0_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.2 | RankCert.sliceK_1_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.3 | RankCert.sliceK_1_1 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.4 | RankCert.sliceK_1_2 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.5 | RankCert.sliceK_1_3 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.6 | RankCert.sliceK_1_4 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.7 | RankCert.sliceK_2_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.8 | RankCert.sliceK_2_1 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.9 | RankCert.sliceK_2_2 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.10 | RankCert.sliceK_2_3 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.11 | RankCert.sliceK_2_4 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.12 | RankCert.sliceK_4_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.13 | RankCert.sliceK_4_1 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.14 | RankCert.sliceK_4_2 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.15 | RankCert.sliceK_4_3 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.16 | RankCert.sliceK_4_4 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.17 | RankCert.sliceK_5_0 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.18 | RankCert.sliceK_5_1 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.19 | RankCert.sliceK_5_2 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.20 | RankCert.sliceK_5_3 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.1.21 | RankCert.sliceK_5_4 supplies its slice of FullSlicesHold | 1.6.1 | 6 | astra-w23 | low | S |
| 1.6.2 | RootCostV5N supplies the chosen root comparisons | 1.6 | 6 | astra-w23 | low | S |
| 1.6.2.1 | Product rootCostV_6_16 under the shared narrow rank instance for load 6, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.1.1 | quota6_16_ok certifies the Product quota for load 6, width 16 | 1.6.2.1 | 6 | astra-w23 | low | S |
| 1.6.2.1.2 | Use G6_16_supported on supported states to specialize the bank guard comparison of 1.6.7 for load 6, width 16 | 1.6.2.1 | 6 | astra-w23 | low | S |
| 1.6.2.1.3 | Oe6_16_pay_eq identifies the exact payment | 1.6.2.1 | 6 | astra-w23 | low | S |
| 1.6.2.1.4 | Oe6_16_items_eq identifies the supported items | 1.6.2.1 | 6 | astra-w23 | low | S |
| 1.6.2.2 | Product rootCostV_7_16 under the shared narrow rank instance for load 7, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.2.1 | quota7_16_ok certifies the Product quota for load 7, width 16 | 1.6.2.2 | 6 | astra-w23 | low | S |
| 1.6.2.2.2 | Use G7_16_bankG to specialize the bank guard comparison of 1.6.7 for load 7, width 16 | 1.6.2.2 | 6 | astra-w23 | low | S |
| 1.6.2.3 | Product rootCostV_8_16 under the shared narrow rank instance for load 8, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.3.1 | quota8_16_ok certifies the Product quota for load 8, width 16 | 1.6.2.3 | 6 | astra-w23 | low | S |
| 1.6.2.3.2 | Use G8_16_bankG to specialize the bank guard comparison of 1.6.7 for load 8, width 16 | 1.6.2.3 | 6 | astra-w23 | low | S |
| 1.6.2.4 | Product rootCostV_9_16 under the shared narrow rank instance for load 9, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.4.1 | quota9_16_ok certifies the Product quota for load 9, width 16 | 1.6.2.4 | 6 | astra-w23 | low | S |
| 1.6.2.4.2 | Use G9_16_bankG to specialize the bank guard comparison of 1.6.7 for load 9, width 16 | 1.6.2.4 | 6 | astra-w23 | low | S |
| 1.6.2.5 | Product rootCostV_10_16 under the shared narrow rank instance for load 10, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.5.1 | quota10_16_ok certifies the Product quota for load 10, width 16 | 1.6.2.5 | 6 | astra-w23 | low | S |
| 1.6.2.5.2 | Use G10_16_bankG to specialize the bank guard comparison of 1.6.7 for load 10, width 16 | 1.6.2.5 | 6 | astra-w23 | low | S |
| 1.6.2.6 | Product rootCostV_11_16 under the shared narrow rank instance for load 11, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.6.1 | quota11_16_ok certifies the Product quota for load 11, width 16 | 1.6.2.6 | 6 | astra-w23 | low | S |
| 1.6.2.6.2 | Use G11_16_bankG to specialize the bank guard comparison of 1.6.7 for load 11, width 16 | 1.6.2.6 | 6 | astra-w23 | low | S |
| 1.6.2.7 | Product rootCostV_12_16 under the shared narrow rank instance for load 12, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.7.1 | quota12_16_ok certifies the Product quota for load 12, width 16 | 1.6.2.7 | 6 | astra-w23 | low | S |
| 1.6.2.7.2 | Use G12_16_bankG to specialize the bank guard comparison of 1.6.7 for load 12, width 16 | 1.6.2.7 | 6 | astra-w23 | low | S |
| 1.6.2.8 | Product rootCostV_13_16 under the shared narrow rank instance for load 13, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.8.1 | quota13_16_ok certifies the Product quota for load 13, width 16 | 1.6.2.8 | 6 | astra-w23 | low | S |
| 1.6.2.8.2 | Use G13_16_bankG to specialize the bank guard comparison of 1.6.7 for load 13, width 16 | 1.6.2.8 | 6 | astra-w23 | low | S |
| 1.6.2.9 | Product rootCostV_14_16 under the shared narrow rank instance for load 14, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.9.1 | quota14_16_ok certifies the Product quota for load 14, width 16 | 1.6.2.9 | 6 | astra-w23 | low | S |
| 1.6.2.9.2 | Use G14_16_bankG to specialize the bank guard comparison of 1.6.7 for load 14, width 16 | 1.6.2.9 | 6 | astra-w23 | low | S |
| 1.6.2.10 | Product rootCostV_15_16 under the shared narrow rank instance for load 15, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.10.1 | quota15_16_ok certifies the Product quota for load 15, width 16 | 1.6.2.10 | 6 | astra-w23 | low | S |
| 1.6.2.10.2 | Use G15_16_bankG to specialize the bank guard comparison of 1.6.7 for load 15, width 16 | 1.6.2.10 | 6 | astra-w23 | low | S |
| 1.6.2.11 | Product rootCostV_16_16 under the shared narrow rank instance for load 16, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.11.1 | quota16_16_ok certifies the Product quota for load 16, width 16 | 1.6.2.11 | 6 | astra-w23 | low | S |
| 1.6.2.11.2 | Use G16_16_bankG to specialize the bank guard comparison of 1.6.7 for load 16, width 16 | 1.6.2.11 | 6 | astra-w23 | low | S |
| 1.6.2.12 | Product rootCostV_17_16 under the shared narrow rank instance for load 17, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.12.1 | quota17_16_ok certifies the Product quota for load 17, width 16 | 1.6.2.12 | 6 | astra-w23 | low | S |
| 1.6.2.12.2 | Use G17_16_bankG to specialize the bank guard comparison of 1.6.7 for load 17, width 16 | 1.6.2.12 | 6 | astra-w23 | low | S |
| 1.6.2.13 | Product rootCostV_18_16 under the shared narrow rank instance for load 18, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.13.1 | quota18_16_ok certifies the Product quota for load 18, width 16 | 1.6.2.13 | 6 | astra-w23 | low | S |
| 1.6.2.13.2 | Use G18_16_bankG to specialize the bank guard comparison of 1.6.7 for load 18, width 16 | 1.6.2.13 | 6 | astra-w23 | low | S |
| 1.6.2.14 | Product rootCostV_19_16 under the shared narrow rank instance for load 19, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.14.1 | quota19_16_ok certifies the Product quota for load 19, width 16 | 1.6.2.14 | 6 | astra-w23 | low | S |
| 1.6.2.14.2 | Use G19_16_bankG to specialize the bank guard comparison of 1.6.7 for load 19, width 16 | 1.6.2.14 | 6 | astra-w23 | low | S |
| 1.6.2.15 | Product rootCostV_20_16 under the shared narrow rank instance for load 20, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.15.1 | quota20_16_ok certifies the Product quota for load 20, width 16 | 1.6.2.15 | 6 | astra-w23 | low | S |
| 1.6.2.15.2 | Use G20_16_bankG to specialize the bank guard comparison of 1.6.7 for load 20, width 16 | 1.6.2.15 | 6 | astra-w23 | low | S |
| 1.6.2.16 | Product rootCostV_21_16 under the shared narrow rank instance for load 21, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.16.1 | quota21_16_ok certifies the Product quota for load 21, width 16 | 1.6.2.16 | 6 | astra-w23 | low | S |
| 1.6.2.16.2 | Use G21_16_bankG to specialize the bank guard comparison of 1.6.7 for load 21, width 16 | 1.6.2.16 | 6 | astra-w23 | low | S |
| 1.6.2.17 | Product rootCostV_22_16 under the shared narrow rank instance for load 22, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.17.1 | quota22_16_ok certifies the Product quota for load 22, width 16 | 1.6.2.17 | 6 | astra-w23 | low | S |
| 1.6.2.17.2 | Use G22_16_bankG to specialize the bank guard comparison of 1.6.7 for load 22, width 16 | 1.6.2.17 | 6 | astra-w23 | low | S |
| 1.6.2.18 | Product rootCostV_23_16 under the shared narrow rank instance for load 23, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.18.1 | quota23_16_ok certifies the Product quota for load 23, width 16 | 1.6.2.18 | 6 | astra-w23 | low | S |
| 1.6.2.18.2 | Use G23_16_bankG to specialize the bank guard comparison of 1.6.7 for load 23, width 16 | 1.6.2.18 | 6 | astra-w23 | low | S |
| 1.6.2.19 | Product rootCostV_24_16 under the shared narrow rank instance for load 24, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.19.1 | quota24_16_ok certifies the Product quota for load 24, width 16 | 1.6.2.19 | 6 | astra-w23 | low | S |
| 1.6.2.19.2 | Use G24_16_bankG to specialize the bank guard comparison of 1.6.7 for load 24, width 16 | 1.6.2.19 | 6 | astra-w23 | low | S |
| 1.6.2.20 | Product rootCostV_25_16 under the shared narrow rank instance for load 25, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.20.1 | quota25_16_ok certifies the Product quota for load 25, width 16 | 1.6.2.20 | 6 | astra-w23 | low | S |
| 1.6.2.20.2 | Use G25_16_bankG to specialize the bank guard comparison of 1.6.7 for load 25, width 16 | 1.6.2.20 | 6 | astra-w23 | low | S |
| 1.6.2.21 | Product rootCostV_26_16 under the shared narrow rank instance for load 26, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.21.1 | quota26_16_ok certifies the Product quota for load 26, width 16 | 1.6.2.21 | 6 | astra-w23 | low | S |
| 1.6.2.21.2 | Use G26_16_bankG to specialize the bank guard comparison of 1.6.7 for load 26, width 16 | 1.6.2.21 | 6 | astra-w23 | low | S |
| 1.6.2.22 | Product rootCostV_27_16 under the shared narrow rank instance for load 27, width 16 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.22.1 | quota27_16_ok certifies the Product quota for load 27, width 16 | 1.6.2.22 | 6 | astra-w23 | low | S |
| 1.6.2.22.2 | Use G27_16_bankG to specialize the bank guard comparison of 1.6.7 for load 27, width 16 | 1.6.2.22 | 6 | astra-w23 | low | S |
| 1.6.2.23 | Product rootCostV_9_32 under the shared narrow rank instance for load 9, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.23.1 | quota9_32_ok certifies the Product quota for load 9, width 32 | 1.6.2.23 | 6 | astra-w23 | low | S |
| 1.6.2.23.2 | Use G9_32_bankG to specialize the bank guard comparison of 1.6.7 for load 9, width 32 | 1.6.2.23 | 6 | astra-w23 | low | S |
| 1.6.2.24 | Product rootCostV_10_32 under the shared narrow rank instance for load 10, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.24.1 | quota10_32_ok certifies the Product quota for load 10, width 32 | 1.6.2.24 | 6 | astra-w23 | low | S |
| 1.6.2.24.2 | Use G10_32_bankG to specialize the bank guard comparison of 1.6.7 for load 10, width 32 | 1.6.2.24 | 6 | astra-w23 | low | S |
| 1.6.2.25 | Product rootCostV_11_32 under the shared narrow rank instance for load 11, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.25.1 | quota11_32_ok certifies the Product quota for load 11, width 32 | 1.6.2.25 | 6 | astra-w23 | low | S |
| 1.6.2.25.2 | Use G11_32_bankG to specialize the bank guard comparison of 1.6.7 for load 11, width 32 | 1.6.2.25 | 6 | astra-w23 | low | S |
| 1.6.2.26 | Product rootCostV_12_32 under the shared narrow rank instance for load 12, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.26.1 | quota12_32_ok certifies the Product quota for load 12, width 32 | 1.6.2.26 | 6 | astra-w23 | low | S |
| 1.6.2.26.2 | Use G12_32_bankG to specialize the bank guard comparison of 1.6.7 for load 12, width 32 | 1.6.2.26 | 6 | astra-w23 | low | S |
| 1.6.2.27 | Product rootCostV_13_32 under the shared narrow rank instance for load 13, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.27.1 | quota13_32_ok certifies the Product quota for load 13, width 32 | 1.6.2.27 | 6 | astra-w23 | low | S |
| 1.6.2.27.2 | Use G13_32_bankG to specialize the bank guard comparison of 1.6.7 for load 13, width 32 | 1.6.2.27 | 6 | astra-w23 | low | S |
| 1.6.2.28 | Product rootCostV_14_32 under the shared narrow rank instance for load 14, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.28.1 | quota14_32_ok certifies the Product quota for load 14, width 32 | 1.6.2.28 | 6 | astra-w23 | low | S |
| 1.6.2.28.2 | Use G14_32_bankG to specialize the bank guard comparison of 1.6.7 for load 14, width 32 | 1.6.2.28 | 6 | astra-w23 | low | S |
| 1.6.2.29 | Product rootCostV_15_32 under the shared narrow rank instance for load 15, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.29.1 | quota15_32_ok certifies the Product quota for load 15, width 32 | 1.6.2.29 | 6 | astra-w23 | low | S |
| 1.6.2.29.2 | Use G15_32_bankG to specialize the bank guard comparison of 1.6.7 for load 15, width 32 | 1.6.2.29 | 6 | astra-w23 | low | S |
| 1.6.2.30 | Product rootCostV_16_32 under the shared narrow rank instance for load 16, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.30.1 | quota16_32_ok certifies the Product quota for load 16, width 32 | 1.6.2.30 | 6 | astra-w23 | low | S |
| 1.6.2.30.2 | Use G16_32_bankG to specialize the bank guard comparison of 1.6.7 for load 16, width 32 | 1.6.2.30 | 6 | astra-w23 | low | S |
| 1.6.2.31 | Product rootCostV_17_32 under the shared narrow rank instance for load 17, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.31.1 | quota17_32_ok certifies the Product quota for load 17, width 32 | 1.6.2.31 | 6 | astra-w23 | low | S |
| 1.6.2.31.2 | Use G17_32_bankG to specialize the bank guard comparison of 1.6.7 for load 17, width 32 | 1.6.2.31 | 6 | astra-w23 | low | S |
| 1.6.2.32 | Product rootCostV_18_32 under the shared narrow rank instance for load 18, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.32.1 | quota18_32_ok certifies the Product quota for load 18, width 32 | 1.6.2.32 | 6 | astra-w23 | low | S |
| 1.6.2.32.2 | Use G18_32_bankG to specialize the bank guard comparison of 1.6.7 for load 18, width 32 | 1.6.2.32 | 6 | astra-w23 | low | S |
| 1.6.2.33 | Product rootCostV_19_32 under the shared narrow rank instance for load 19, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.33.1 | quota19_32_ok certifies the Product quota for load 19, width 32 | 1.6.2.33 | 6 | astra-w23 | low | S |
| 1.6.2.33.2 | Use G19_32_bankG to specialize the bank guard comparison of 1.6.7 for load 19, width 32 | 1.6.2.33 | 6 | astra-w23 | low | S |
| 1.6.2.34 | Product rootCostV_20_32 under the shared narrow rank instance for load 20, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.34.1 | quota20_32_ok certifies the Product quota for load 20, width 32 | 1.6.2.34 | 6 | astra-w23 | low | S |
| 1.6.2.34.2 | Use G20_32_bankG to specialize the bank guard comparison of 1.6.7 for load 20, width 32 | 1.6.2.34 | 6 | astra-w23 | low | S |
| 1.6.2.35 | Product rootCostV_21_32 under the shared narrow rank instance for load 21, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.35.1 | quota21_32_ok certifies the Product quota for load 21, width 32 | 1.6.2.35 | 6 | astra-w23 | low | S |
| 1.6.2.35.2 | Use G21_32_bankG to specialize the bank guard comparison of 1.6.7 for load 21, width 32 | 1.6.2.35 | 6 | astra-w23 | low | S |
| 1.6.2.36 | Product rootCostV_22_32 under the shared narrow rank instance for load 22, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.36.1 | quota22_32_ok certifies the Product quota for load 22, width 32 | 1.6.2.36 | 6 | astra-w23 | low | S |
| 1.6.2.36.2 | Use G22_32_bankG to specialize the bank guard comparison of 1.6.7 for load 22, width 32 | 1.6.2.36 | 6 | astra-w23 | low | S |
| 1.6.2.37 | Product rootCostV_23_32 under the shared narrow rank instance for load 23, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.37.1 | quota23_32_ok certifies the Product quota for load 23, width 32 | 1.6.2.37 | 6 | astra-w23 | low | S |
| 1.6.2.37.2 | Use G23_32_bankG to specialize the bank guard comparison of 1.6.7 for load 23, width 32 | 1.6.2.37 | 6 | astra-w23 | low | S |
| 1.6.2.38 | Product rootCostV_24_32 under the shared narrow rank instance for load 24, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.38.1 | quota24_32_ok certifies the Product quota for load 24, width 32 | 1.6.2.38 | 6 | astra-w23 | low | S |
| 1.6.2.38.2 | Use G24_32_bankG to specialize the bank guard comparison of 1.6.7 for load 24, width 32 | 1.6.2.38 | 6 | astra-w23 | low | S |
| 1.6.2.39 | Product rootCostV_25_32 under the shared narrow rank instance for load 25, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.39.1 | quota25_32_ok certifies the Product quota for load 25, width 32 | 1.6.2.39 | 6 | astra-w23 | low | S |
| 1.6.2.39.2 | Use G25_32_bankG to specialize the bank guard comparison of 1.6.7 for load 25, width 32 | 1.6.2.39 | 6 | astra-w23 | low | S |
| 1.6.2.40 | Product rootCostV_26_32 under the shared narrow rank instance for load 26, width 32 | 1.6.2 | 6 | astra-w23 | low | S |
| 1.6.2.40.1 | quota26_32_ok certifies the Product quota for load 26, width 32 | 1.6.2.40 | 6 | astra-w23 | low | S |
| 1.6.2.40.2 | Use G26_32_bankG to specialize the bank guard comparison of 1.6.7 for load 26, width 32 | 1.6.2.40 | 6 | astra-w23 | low | S |
| 1.6.3 | Discharge the 99 column targets via ColumnsTBoundsCells | 1.6 | 6 | astra-w23 | low | S |
| 1.6.3.1 | readout_0_8 supplies tgt33 at load 9, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.1.1 | Bound meanRoot by its column target at load 9, width 16 for CellDataV.tbounds | 1.6.3.1 | 6 | astra-w23 | low | S |
| 1.6.3.1.2 | Bound weighted Phi at 2 by its column target at load 9, width 16 for CellDataV.tbounds | 1.6.3.1 | 6 | astra-w23 | low | S |
| 1.6.3.1.3 | Bound feeRoot by its column target at load 9, width 16 for CellDataV.tbounds | 1.6.3.1 | 6 | astra-w23 | low | S |
| 1.6.3.2 | readout_0_9 supplies tgt33 at load 10, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.2.1 | Bound meanRoot by its column target at load 10, width 16 for CellDataV.tbounds | 1.6.3.2 | 6 | astra-w23 | low | S |
| 1.6.3.2.2 | Bound weighted Phi at 2 by its column target at load 10, width 16 for CellDataV.tbounds | 1.6.3.2 | 6 | astra-w23 | low | S |
| 1.6.3.2.3 | Bound feeRoot by its column target at load 10, width 16 for CellDataV.tbounds | 1.6.3.2 | 6 | astra-w23 | low | S |
| 1.6.3.3 | readout_0_10 supplies tgt33 at load 11, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.3.1 | Bound meanRoot by its column target at load 11, width 16 for CellDataV.tbounds | 1.6.3.3 | 6 | astra-w23 | low | S |
| 1.6.3.3.2 | Bound weighted Phi at 2 by its column target at load 11, width 16 for CellDataV.tbounds | 1.6.3.3 | 6 | astra-w23 | low | S |
| 1.6.3.3.3 | Bound feeRoot by its column target at load 11, width 16 for CellDataV.tbounds | 1.6.3.3 | 6 | astra-w23 | low | S |
| 1.6.3.4 | readout_0_11 supplies tgt33 at load 12, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.4.1 | Bound meanRoot by its column target at load 12, width 16 for CellDataV.tbounds | 1.6.3.4 | 6 | astra-w23 | low | S |
| 1.6.3.4.2 | Bound weighted Phi at 2 by its column target at load 12, width 16 for CellDataV.tbounds | 1.6.3.4 | 6 | astra-w23 | low | S |
| 1.6.3.4.3 | Bound feeRoot by its column target at load 12, width 16 for CellDataV.tbounds | 1.6.3.4 | 6 | astra-w23 | low | S |
| 1.6.3.5 | readout_0_12 supplies tgt33 at load 13, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.5.1 | Bound meanRoot by its column target at load 13, width 16 for CellDataV.tbounds | 1.6.3.5 | 6 | astra-w23 | low | S |
| 1.6.3.5.2 | Bound weighted Phi at 2 by its column target at load 13, width 16 for CellDataV.tbounds | 1.6.3.5 | 6 | astra-w23 | low | S |
| 1.6.3.5.3 | Bound feeRoot by its column target at load 13, width 16 for CellDataV.tbounds | 1.6.3.5 | 6 | astra-w23 | low | S |
| 1.6.3.6 | readout_0_13 supplies tgt33 at load 14, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.6.1 | Bound meanRoot by its column target at load 14, width 16 for CellDataV.tbounds | 1.6.3.6 | 6 | astra-w23 | low | S |
| 1.6.3.6.2 | Bound weighted Phi at 2 by its column target at load 14, width 16 for CellDataV.tbounds | 1.6.3.6 | 6 | astra-w23 | low | S |
| 1.6.3.6.3 | Bound feeRoot by its column target at load 14, width 16 for CellDataV.tbounds | 1.6.3.6 | 6 | astra-w23 | low | S |
| 1.6.3.7 | readout_0_14 supplies tgt33 at load 15, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.7.1 | Bound meanRoot by its column target at load 15, width 16 for CellDataV.tbounds | 1.6.3.7 | 6 | astra-w23 | low | S |
| 1.6.3.7.2 | Bound weighted Phi at 2 by its column target at load 15, width 16 for CellDataV.tbounds | 1.6.3.7 | 6 | astra-w23 | low | S |
| 1.6.3.7.3 | Bound feeRoot by its column target at load 15, width 16 for CellDataV.tbounds | 1.6.3.7 | 6 | astra-w23 | low | S |
| 1.6.3.8 | readout_0_15 supplies tgt33 at load 16, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.8.1 | Bound meanRoot by its column target at load 16, width 16 for CellDataV.tbounds | 1.6.3.8 | 6 | astra-w23 | low | S |
| 1.6.3.8.2 | Bound weighted Phi at 2 by its column target at load 16, width 16 for CellDataV.tbounds | 1.6.3.8 | 6 | astra-w23 | low | S |
| 1.6.3.8.3 | Bound feeRoot by its column target at load 16, width 16 for CellDataV.tbounds | 1.6.3.8 | 6 | astra-w23 | low | S |
| 1.6.3.9 | readout_0_16 supplies tgt33 at load 17, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.9.1 | Bound meanRoot by its column target at load 17, width 16 for CellDataV.tbounds | 1.6.3.9 | 6 | astra-w23 | low | S |
| 1.6.3.9.2 | Bound weighted Phi at 2 by its column target at load 17, width 16 for CellDataV.tbounds | 1.6.3.9 | 6 | astra-w23 | low | S |
| 1.6.3.9.3 | Bound feeRoot by its column target at load 17, width 16 for CellDataV.tbounds | 1.6.3.9 | 6 | astra-w23 | low | S |
| 1.6.3.10 | readout_0_17 supplies tgt33 at load 18, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.10.1 | Bound meanRoot by its column target at load 18, width 16 for CellDataV.tbounds | 1.6.3.10 | 6 | astra-w23 | low | S |
| 1.6.3.10.2 | Bound weighted Phi at 2 by its column target at load 18, width 16 for CellDataV.tbounds | 1.6.3.10 | 6 | astra-w23 | low | S |
| 1.6.3.10.3 | Bound feeRoot by its column target at load 18, width 16 for CellDataV.tbounds | 1.6.3.10 | 6 | astra-w23 | low | S |
| 1.6.3.11 | readout_0_18 supplies tgt33 at load 19, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.11.1 | Bound meanRoot by its column target at load 19, width 16 for CellDataV.tbounds | 1.6.3.11 | 6 | astra-w23 | low | S |
| 1.6.3.11.2 | Bound weighted Phi at 2 by its column target at load 19, width 16 for CellDataV.tbounds | 1.6.3.11 | 6 | astra-w23 | low | S |
| 1.6.3.11.3 | Bound feeRoot by its column target at load 19, width 16 for CellDataV.tbounds | 1.6.3.11 | 6 | astra-w23 | low | S |
| 1.6.3.12 | readout_0_19 supplies tgt33 at load 20, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.12.1 | Bound meanRoot by its column target at load 20, width 16 for CellDataV.tbounds | 1.6.3.12 | 6 | astra-w23 | low | S |
| 1.6.3.12.2 | Bound weighted Phi at 2 by its column target at load 20, width 16 for CellDataV.tbounds | 1.6.3.12 | 6 | astra-w23 | low | S |
| 1.6.3.12.3 | Bound feeRoot by its column target at load 20, width 16 for CellDataV.tbounds | 1.6.3.12 | 6 | astra-w23 | low | S |
| 1.6.3.13 | readout_0_20 supplies tgt33 at load 21, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.13.1 | Bound meanRoot by its column target at load 21, width 16 for CellDataV.tbounds | 1.6.3.13 | 6 | astra-w23 | low | S |
| 1.6.3.13.2 | Bound weighted Phi at 2 by its column target at load 21, width 16 for CellDataV.tbounds | 1.6.3.13 | 6 | astra-w23 | low | S |
| 1.6.3.13.3 | Bound feeRoot by its column target at load 21, width 16 for CellDataV.tbounds | 1.6.3.13 | 6 | astra-w23 | low | S |
| 1.6.3.14 | readout_0_21 supplies tgt33 at load 22, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.14.1 | Bound meanRoot by its column target at load 22, width 16 for CellDataV.tbounds | 1.6.3.14 | 6 | astra-w23 | low | S |
| 1.6.3.14.2 | Bound weighted Phi at 2 by its column target at load 22, width 16 for CellDataV.tbounds | 1.6.3.14 | 6 | astra-w23 | low | S |
| 1.6.3.14.3 | Bound feeRoot by its column target at load 22, width 16 for CellDataV.tbounds | 1.6.3.14 | 6 | astra-w23 | low | S |
| 1.6.3.15 | readout_0_22 supplies tgt33 at load 23, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.15.1 | Bound meanRoot by its column target at load 23, width 16 for CellDataV.tbounds | 1.6.3.15 | 6 | astra-w23 | low | S |
| 1.6.3.15.2 | Bound weighted Phi at 2 by its column target at load 23, width 16 for CellDataV.tbounds | 1.6.3.15 | 6 | astra-w23 | low | S |
| 1.6.3.15.3 | Bound feeRoot by its column target at load 23, width 16 for CellDataV.tbounds | 1.6.3.15 | 6 | astra-w23 | low | S |
| 1.6.3.16 | readout_0_23 supplies tgt33 at load 24, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.16.1 | Bound meanRoot by its column target at load 24, width 16 for CellDataV.tbounds | 1.6.3.16 | 6 | astra-w23 | low | S |
| 1.6.3.16.2 | Bound weighted Phi at 2 by its column target at load 24, width 16 for CellDataV.tbounds | 1.6.3.16 | 6 | astra-w23 | low | S |
| 1.6.3.16.3 | Bound feeRoot by its column target at load 24, width 16 for CellDataV.tbounds | 1.6.3.16 | 6 | astra-w23 | low | S |
| 1.6.3.17 | readout_0_24 supplies tgt33 at load 25, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.17.1 | Bound meanRoot by its column target at load 25, width 16 for CellDataV.tbounds | 1.6.3.17 | 6 | astra-w23 | low | S |
| 1.6.3.17.2 | Bound weighted Phi at 2 by its column target at load 25, width 16 for CellDataV.tbounds | 1.6.3.17 | 6 | astra-w23 | low | S |
| 1.6.3.17.3 | Bound feeRoot by its column target at load 25, width 16 for CellDataV.tbounds | 1.6.3.17 | 6 | astra-w23 | low | S |
| 1.6.3.18 | readout_0_25 supplies tgt33 at load 26, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.18.1 | Bound meanRoot by its column target at load 26, width 16 for CellDataV.tbounds | 1.6.3.18 | 6 | astra-w23 | low | S |
| 1.6.3.18.2 | Bound weighted Phi at 2 by its column target at load 26, width 16 for CellDataV.tbounds | 1.6.3.18 | 6 | astra-w23 | low | S |
| 1.6.3.18.3 | Bound feeRoot by its column target at load 26, width 16 for CellDataV.tbounds | 1.6.3.18 | 6 | astra-w23 | low | S |
| 1.6.3.19 | readout_0_26 supplies tgt33 at load 27, width 16 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.19.1 | Bound meanRoot by its column target at load 27, width 16 for CellDataV.tbounds | 1.6.3.19 | 6 | astra-w23 | low | S |
| 1.6.3.19.2 | Bound weighted Phi at 2 by its column target at load 27, width 16 for CellDataV.tbounds | 1.6.3.19 | 6 | astra-w23 | low | S |
| 1.6.3.19.3 | Bound feeRoot by its column target at load 27, width 16 for CellDataV.tbounds | 1.6.3.19 | 6 | astra-w23 | low | S |
| 1.6.3.20 | readout_1_11 supplies tgt33 at load 12, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.20.1 | Bound meanRoot by its column target at load 12, width 32 for CellDataV.tbounds | 1.6.3.20 | 6 | astra-w23 | low | S |
| 1.6.3.20.2 | Bound weighted Phi at 2 by its column target at load 12, width 32 for CellDataV.tbounds | 1.6.3.20 | 6 | astra-w23 | low | S |
| 1.6.3.20.3 | Bound feeRoot by its column target at load 12, width 32 for CellDataV.tbounds | 1.6.3.20 | 6 | astra-w23 | low | S |
| 1.6.3.21 | readout_1_12 supplies tgt33 at load 13, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.21.1 | Bound meanRoot by its column target at load 13, width 32 for CellDataV.tbounds | 1.6.3.21 | 6 | astra-w23 | low | S |
| 1.6.3.21.2 | Bound weighted Phi at 2 by its column target at load 13, width 32 for CellDataV.tbounds | 1.6.3.21 | 6 | astra-w23 | low | S |
| 1.6.3.21.3 | Bound feeRoot by its column target at load 13, width 32 for CellDataV.tbounds | 1.6.3.21 | 6 | astra-w23 | low | S |
| 1.6.3.22 | readout_1_13 supplies tgt33 at load 14, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.22.1 | Bound meanRoot by its column target at load 14, width 32 for CellDataV.tbounds | 1.6.3.22 | 6 | astra-w23 | low | S |
| 1.6.3.22.2 | Bound weighted Phi at 2 by its column target at load 14, width 32 for CellDataV.tbounds | 1.6.3.22 | 6 | astra-w23 | low | S |
| 1.6.3.22.3 | Bound feeRoot by its column target at load 14, width 32 for CellDataV.tbounds | 1.6.3.22 | 6 | astra-w23 | low | S |
| 1.6.3.23 | readout_1_14 supplies tgt33 at load 15, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.23.1 | Bound meanRoot by its column target at load 15, width 32 for CellDataV.tbounds | 1.6.3.23 | 6 | astra-w23 | low | S |
| 1.6.3.23.2 | Bound weighted Phi at 2 by its column target at load 15, width 32 for CellDataV.tbounds | 1.6.3.23 | 6 | astra-w23 | low | S |
| 1.6.3.23.3 | Bound feeRoot by its column target at load 15, width 32 for CellDataV.tbounds | 1.6.3.23 | 6 | astra-w23 | low | S |
| 1.6.3.24 | readout_1_15 supplies tgt33 at load 16, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.24.1 | Bound meanRoot by its column target at load 16, width 32 for CellDataV.tbounds | 1.6.3.24 | 6 | astra-w23 | low | S |
| 1.6.3.24.2 | Bound weighted Phi at 2 by its column target at load 16, width 32 for CellDataV.tbounds | 1.6.3.24 | 6 | astra-w23 | low | S |
| 1.6.3.24.3 | Bound feeRoot by its column target at load 16, width 32 for CellDataV.tbounds | 1.6.3.24 | 6 | astra-w23 | low | S |
| 1.6.3.25 | readout_1_16 supplies tgt33 at load 17, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.25.1 | Bound meanRoot by its column target at load 17, width 32 for CellDataV.tbounds | 1.6.3.25 | 6 | astra-w23 | low | S |
| 1.6.3.25.2 | Bound weighted Phi at 2 by its column target at load 17, width 32 for CellDataV.tbounds | 1.6.3.25 | 6 | astra-w23 | low | S |
| 1.6.3.25.3 | Bound feeRoot by its column target at load 17, width 32 for CellDataV.tbounds | 1.6.3.25 | 6 | astra-w23 | low | S |
| 1.6.3.26 | readout_1_17 supplies tgt33 at load 18, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.26.1 | Bound meanRoot by its column target at load 18, width 32 for CellDataV.tbounds | 1.6.3.26 | 6 | astra-w23 | low | S |
| 1.6.3.26.2 | Bound weighted Phi at 2 by its column target at load 18, width 32 for CellDataV.tbounds | 1.6.3.26 | 6 | astra-w23 | low | S |
| 1.6.3.26.3 | Bound feeRoot by its column target at load 18, width 32 for CellDataV.tbounds | 1.6.3.26 | 6 | astra-w23 | low | S |
| 1.6.3.27 | readout_1_18 supplies tgt33 at load 19, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.27.1 | Bound meanRoot by its column target at load 19, width 32 for CellDataV.tbounds | 1.6.3.27 | 6 | astra-w23 | low | S |
| 1.6.3.27.2 | Bound weighted Phi at 2 by its column target at load 19, width 32 for CellDataV.tbounds | 1.6.3.27 | 6 | astra-w23 | low | S |
| 1.6.3.27.3 | Bound feeRoot by its column target at load 19, width 32 for CellDataV.tbounds | 1.6.3.27 | 6 | astra-w23 | low | S |
| 1.6.3.28 | readout_1_19 supplies tgt33 at load 20, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.28.1 | Bound meanRoot by its column target at load 20, width 32 for CellDataV.tbounds | 1.6.3.28 | 6 | astra-w23 | low | S |
| 1.6.3.28.2 | Bound weighted Phi at 2 by its column target at load 20, width 32 for CellDataV.tbounds | 1.6.3.28 | 6 | astra-w23 | low | S |
| 1.6.3.28.3 | Bound feeRoot by its column target at load 20, width 32 for CellDataV.tbounds | 1.6.3.28 | 6 | astra-w23 | low | S |
| 1.6.3.29 | readout_1_20 supplies tgt33 at load 21, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.29.1 | Bound meanRoot by its column target at load 21, width 32 for CellDataV.tbounds | 1.6.3.29 | 6 | astra-w23 | low | S |
| 1.6.3.29.2 | Bound weighted Phi at 2 by its column target at load 21, width 32 for CellDataV.tbounds | 1.6.3.29 | 6 | astra-w23 | low | S |
| 1.6.3.29.3 | Bound feeRoot by its column target at load 21, width 32 for CellDataV.tbounds | 1.6.3.29 | 6 | astra-w23 | low | S |
| 1.6.3.30 | readout_1_21 supplies tgt33 at load 22, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.30.1 | Bound meanRoot by its column target at load 22, width 32 for CellDataV.tbounds | 1.6.3.30 | 6 | astra-w23 | low | S |
| 1.6.3.30.2 | Bound weighted Phi at 2 by its column target at load 22, width 32 for CellDataV.tbounds | 1.6.3.30 | 6 | astra-w23 | low | S |
| 1.6.3.30.3 | Bound feeRoot by its column target at load 22, width 32 for CellDataV.tbounds | 1.6.3.30 | 6 | astra-w23 | low | S |
| 1.6.3.31 | readout_1_22 supplies tgt33 at load 23, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.31.1 | Bound meanRoot by its column target at load 23, width 32 for CellDataV.tbounds | 1.6.3.31 | 6 | astra-w23 | low | S |
| 1.6.3.31.2 | Bound weighted Phi at 2 by its column target at load 23, width 32 for CellDataV.tbounds | 1.6.3.31 | 6 | astra-w23 | low | S |
| 1.6.3.31.3 | Bound feeRoot by its column target at load 23, width 32 for CellDataV.tbounds | 1.6.3.31 | 6 | astra-w23 | low | S |
| 1.6.3.32 | readout_1_23 supplies tgt33 at load 24, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.32.1 | Bound meanRoot by its column target at load 24, width 32 for CellDataV.tbounds | 1.6.3.32 | 6 | astra-w23 | low | S |
| 1.6.3.32.2 | Bound weighted Phi at 2 by its column target at load 24, width 32 for CellDataV.tbounds | 1.6.3.32 | 6 | astra-w23 | low | S |
| 1.6.3.32.3 | Bound feeRoot by its column target at load 24, width 32 for CellDataV.tbounds | 1.6.3.32 | 6 | astra-w23 | low | S |
| 1.6.3.33 | readout_1_24 supplies tgt33 at load 25, width 32 | 1.6.3 | 6 | astra-w23 | low | S |
| 1.6.3.33.1 | Bound meanRoot by its column target at load 25, width 32 for CellDataV.tbounds | 1.6.3.33 | 6 | astra-w23 | low | S |
| 1.6.3.33.2 | Bound weighted Phi at 2 by its column target at load 25, width 32 for CellDataV.tbounds | 1.6.3.33 | 6 | astra-w23 | low | S |
| 1.6.3.33.3 | Bound feeRoot by its column target at load 25, width 32 for CellDataV.tbounds | 1.6.3.33 | 6 | astra-w23 | low | S |
| 1.6.4 | Use the three column sums of ColumnsTargets | 1.6 | 6 | astra-w23 | low | S |
| 1.6.5 | Validate the memory-safe replacement for the scalar and store proofs on both roots | 1.6 | 1 | astra-w23 | med | S |
| 1.6.5.1 | Check the folded scalar selector on the compiled cell inputs | 1.6.5 | 0 | astra-w23 | low | S |
| 1.6.5.2 | Check the store assembly at empty aligned set | 1.6.5 | 0 | astra-w23 | low | S |
| 1.6.5.3 | Check the rebuilt narrow rank consumer | 1.6.5 | 0 | astra-w23 | low | S |
| 1.6.6 | Apply the aligned table estimates outside isProductCell | 1.6 | 6 | astra-w23 | low | S |
| 1.6.6.1 | Aligned cell at load 1, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.1.1 | aligned_mean bounds the linear fee at load 1, width 16 | 1.6.6.1 | 6 | astra-w23 | low | S |
| 1.6.6.1.2 | aligned_fee bounds the true direct fee at load 1, width 16 | 1.6.6.1 | 6 | astra-w23 | low | S |
| 1.6.6.2 | Aligned cell at load 2, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.2.1 | aligned_mean bounds the linear fee at load 2, width 16 | 1.6.6.2 | 6 | astra-w23 | low | S |
| 1.6.6.2.2 | aligned_fee bounds the true direct fee at load 2, width 16 | 1.6.6.2 | 6 | astra-w23 | low | S |
| 1.6.6.3 | Aligned cell at load 3, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.3.1 | aligned_mean bounds the linear fee at load 3, width 16 | 1.6.6.3 | 6 | astra-w23 | low | S |
| 1.6.6.3.2 | aligned_fee bounds the true direct fee at load 3, width 16 | 1.6.6.3 | 6 | astra-w23 | low | S |
| 1.6.6.4 | Aligned cell at load 4, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.4.1 | aligned_mean bounds the linear fee at load 4, width 16 | 1.6.6.4 | 6 | astra-w23 | low | S |
| 1.6.6.4.2 | aligned_fee bounds the true direct fee at load 4, width 16 | 1.6.6.4 | 6 | astra-w23 | low | S |
| 1.6.6.5 | Aligned cell at load 5, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.5.1 | aligned_mean bounds the linear fee at load 5, width 16 | 1.6.6.5 | 6 | astra-w23 | low | S |
| 1.6.6.5.2 | aligned_fee bounds the true direct fee at load 5, width 16 | 1.6.6.5 | 6 | astra-w23 | low | S |
| 1.6.6.6 | Aligned cell at load 28, width 16 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.6.1 | aligned_mean bounds the linear fee at load 28, width 16 | 1.6.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.6.2 | aligned_fee bounds the true direct fee at load 28, width 16 | 1.6.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.7 | Aligned cell at load 1, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.7.1 | aligned_mean bounds the linear fee at load 1, width 32 | 1.6.6.7 | 6 | astra-w23 | low | S |
| 1.6.6.7.2 | aligned_fee bounds the true direct fee at load 1, width 32 | 1.6.6.7 | 6 | astra-w23 | low | S |
| 1.6.6.8 | Aligned cell at load 2, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.8.1 | aligned_mean bounds the linear fee at load 2, width 32 | 1.6.6.8 | 6 | astra-w23 | low | S |
| 1.6.6.8.2 | aligned_fee bounds the true direct fee at load 2, width 32 | 1.6.6.8 | 6 | astra-w23 | low | S |
| 1.6.6.9 | Aligned cell at load 3, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.9.1 | aligned_mean bounds the linear fee at load 3, width 32 | 1.6.6.9 | 6 | astra-w23 | low | S |
| 1.6.6.9.2 | aligned_fee bounds the true direct fee at load 3, width 32 | 1.6.6.9 | 6 | astra-w23 | low | S |
| 1.6.6.10 | Aligned cell at load 4, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.10.1 | aligned_mean bounds the linear fee at load 4, width 32 | 1.6.6.10 | 6 | astra-w23 | low | S |
| 1.6.6.10.2 | aligned_fee bounds the true direct fee at load 4, width 32 | 1.6.6.10 | 6 | astra-w23 | low | S |
| 1.6.6.11 | Aligned cell at load 5, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.11.1 | aligned_mean bounds the linear fee at load 5, width 32 | 1.6.6.11 | 6 | astra-w23 | low | S |
| 1.6.6.11.2 | aligned_fee bounds the true direct fee at load 5, width 32 | 1.6.6.11 | 6 | astra-w23 | low | S |
| 1.6.6.12 | Aligned cell at load 6, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.12.1 | aligned_mean bounds the linear fee at load 6, width 32 | 1.6.6.12 | 6 | astra-w23 | low | S |
| 1.6.6.12.2 | aligned_fee bounds the true direct fee at load 6, width 32 | 1.6.6.12 | 6 | astra-w23 | low | S |
| 1.6.6.13 | Aligned cell at load 7, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.13.1 | aligned_mean bounds the linear fee at load 7, width 32 | 1.6.6.13 | 6 | astra-w23 | low | S |
| 1.6.6.13.2 | aligned_fee bounds the true direct fee at load 7, width 32 | 1.6.6.13 | 6 | astra-w23 | low | S |
| 1.6.6.14 | Aligned cell at load 8, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.14.1 | aligned_mean bounds the linear fee at load 8, width 32 | 1.6.6.14 | 6 | astra-w23 | low | S |
| 1.6.6.14.2 | aligned_fee bounds the true direct fee at load 8, width 32 | 1.6.6.14 | 6 | astra-w23 | low | S |
| 1.6.6.15 | Aligned cell at load 27, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.15.1 | aligned_mean bounds the linear fee at load 27, width 32 | 1.6.6.15 | 6 | astra-w23 | low | S |
| 1.6.6.15.2 | aligned_fee bounds the true direct fee at load 27, width 32 | 1.6.6.15 | 6 | astra-w23 | low | S |
| 1.6.6.16 | Aligned cell at load 28, width 32 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.16.1 | aligned_mean bounds the linear fee at load 28, width 32 | 1.6.6.16 | 6 | astra-w23 | low | S |
| 1.6.6.16.2 | aligned_fee bounds the true direct fee at load 28, width 32 | 1.6.6.16 | 6 | astra-w23 | low | S |
| 1.6.6.17 | Aligned cell at load 1, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.17.1 | aligned_mean bounds the linear fee at load 1, width 64 | 1.6.6.17 | 6 | astra-w23 | low | S |
| 1.6.6.17.2 | aligned_fee bounds the true direct fee at load 1, width 64 | 1.6.6.17 | 6 | astra-w23 | low | S |
| 1.6.6.18 | Aligned cell at load 2, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.18.1 | aligned_mean bounds the linear fee at load 2, width 64 | 1.6.6.18 | 6 | astra-w23 | low | S |
| 1.6.6.18.2 | aligned_fee bounds the true direct fee at load 2, width 64 | 1.6.6.18 | 6 | astra-w23 | low | S |
| 1.6.6.19 | Aligned cell at load 3, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.19.1 | aligned_mean bounds the linear fee at load 3, width 64 | 1.6.6.19 | 6 | astra-w23 | low | S |
| 1.6.6.19.2 | aligned_fee bounds the true direct fee at load 3, width 64 | 1.6.6.19 | 6 | astra-w23 | low | S |
| 1.6.6.20 | Aligned cell at load 4, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.20.1 | aligned_mean bounds the linear fee at load 4, width 64 | 1.6.6.20 | 6 | astra-w23 | low | S |
| 1.6.6.20.2 | aligned_fee bounds the true direct fee at load 4, width 64 | 1.6.6.20 | 6 | astra-w23 | low | S |
| 1.6.6.21 | Aligned cell at load 5, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.21.1 | aligned_mean bounds the linear fee at load 5, width 64 | 1.6.6.21 | 6 | astra-w23 | low | S |
| 1.6.6.21.2 | aligned_fee bounds the true direct fee at load 5, width 64 | 1.6.6.21 | 6 | astra-w23 | low | S |
| 1.6.6.22 | Aligned cell at load 6, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.22.1 | aligned_mean bounds the linear fee at load 6, width 64 | 1.6.6.22 | 6 | astra-w23 | low | S |
| 1.6.6.22.2 | aligned_fee bounds the true direct fee at load 6, width 64 | 1.6.6.22 | 6 | astra-w23 | low | S |
| 1.6.6.23 | Aligned cell at load 7, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.23.1 | aligned_mean bounds the linear fee at load 7, width 64 | 1.6.6.23 | 6 | astra-w23 | low | S |
| 1.6.6.23.2 | aligned_fee bounds the true direct fee at load 7, width 64 | 1.6.6.23 | 6 | astra-w23 | low | S |
| 1.6.6.24 | Aligned cell at load 8, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.24.1 | aligned_mean bounds the linear fee at load 8, width 64 | 1.6.6.24 | 6 | astra-w23 | low | S |
| 1.6.6.24.2 | aligned_fee bounds the true direct fee at load 8, width 64 | 1.6.6.24 | 6 | astra-w23 | low | S |
| 1.6.6.25 | Aligned cell at load 9, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.25.1 | aligned_mean bounds the linear fee at load 9, width 64 | 1.6.6.25 | 6 | astra-w23 | low | S |
| 1.6.6.25.2 | aligned_fee bounds the true direct fee at load 9, width 64 | 1.6.6.25 | 6 | astra-w23 | low | S |
| 1.6.6.26 | Aligned cell at load 10, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.26.1 | aligned_mean bounds the linear fee at load 10, width 64 | 1.6.6.26 | 6 | astra-w23 | low | S |
| 1.6.6.26.2 | aligned_fee bounds the true direct fee at load 10, width 64 | 1.6.6.26 | 6 | astra-w23 | low | S |
| 1.6.6.27 | Aligned cell at load 11, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.27.1 | aligned_mean bounds the linear fee at load 11, width 64 | 1.6.6.27 | 6 | astra-w23 | low | S |
| 1.6.6.27.2 | aligned_fee bounds the true direct fee at load 11, width 64 | 1.6.6.27 | 6 | astra-w23 | low | S |
| 1.6.6.28 | Aligned cell at load 12, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.28.1 | aligned_mean bounds the linear fee at load 12, width 64 | 1.6.6.28 | 6 | astra-w23 | low | S |
| 1.6.6.28.2 | aligned_fee bounds the true direct fee at load 12, width 64 | 1.6.6.28 | 6 | astra-w23 | low | S |
| 1.6.6.29 | Aligned cell at load 13, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.29.1 | aligned_mean bounds the linear fee at load 13, width 64 | 1.6.6.29 | 6 | astra-w23 | low | S |
| 1.6.6.29.2 | aligned_fee bounds the true direct fee at load 13, width 64 | 1.6.6.29 | 6 | astra-w23 | low | S |
| 1.6.6.30 | Aligned cell at load 14, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.30.1 | aligned_mean bounds the linear fee at load 14, width 64 | 1.6.6.30 | 6 | astra-w23 | low | S |
| 1.6.6.30.2 | aligned_fee bounds the true direct fee at load 14, width 64 | 1.6.6.30 | 6 | astra-w23 | low | S |
| 1.6.6.31 | Aligned cell at load 15, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.31.1 | aligned_mean bounds the linear fee at load 15, width 64 | 1.6.6.31 | 6 | astra-w23 | low | S |
| 1.6.6.31.2 | aligned_fee bounds the true direct fee at load 15, width 64 | 1.6.6.31 | 6 | astra-w23 | low | S |
| 1.6.6.32 | Aligned cell at load 16, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.32.1 | aligned_mean bounds the linear fee at load 16, width 64 | 1.6.6.32 | 6 | astra-w23 | low | S |
| 1.6.6.32.2 | aligned_fee bounds the true direct fee at load 16, width 64 | 1.6.6.32 | 6 | astra-w23 | low | S |
| 1.6.6.33 | Aligned cell at load 17, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.33.1 | aligned_mean bounds the linear fee at load 17, width 64 | 1.6.6.33 | 6 | astra-w23 | low | S |
| 1.6.6.33.2 | aligned_fee bounds the true direct fee at load 17, width 64 | 1.6.6.33 | 6 | astra-w23 | low | S |
| 1.6.6.34 | Aligned cell at load 18, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.34.1 | aligned_mean bounds the linear fee at load 18, width 64 | 1.6.6.34 | 6 | astra-w23 | low | S |
| 1.6.6.34.2 | aligned_fee bounds the true direct fee at load 18, width 64 | 1.6.6.34 | 6 | astra-w23 | low | S |
| 1.6.6.35 | Aligned cell at load 19, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.35.1 | aligned_mean bounds the linear fee at load 19, width 64 | 1.6.6.35 | 6 | astra-w23 | low | S |
| 1.6.6.35.2 | aligned_fee bounds the true direct fee at load 19, width 64 | 1.6.6.35 | 6 | astra-w23 | low | S |
| 1.6.6.36 | Aligned cell at load 20, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.36.1 | aligned_mean bounds the linear fee at load 20, width 64 | 1.6.6.36 | 6 | astra-w23 | low | S |
| 1.6.6.36.2 | aligned_fee bounds the true direct fee at load 20, width 64 | 1.6.6.36 | 6 | astra-w23 | low | S |
| 1.6.6.37 | Aligned cell at load 21, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.37.1 | aligned_mean bounds the linear fee at load 21, width 64 | 1.6.6.37 | 6 | astra-w23 | low | S |
| 1.6.6.37.2 | aligned_fee bounds the true direct fee at load 21, width 64 | 1.6.6.37 | 6 | astra-w23 | low | S |
| 1.6.6.38 | Aligned cell at load 22, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.38.1 | aligned_mean bounds the linear fee at load 22, width 64 | 1.6.6.38 | 6 | astra-w23 | low | S |
| 1.6.6.38.2 | aligned_fee bounds the true direct fee at load 22, width 64 | 1.6.6.38 | 6 | astra-w23 | low | S |
| 1.6.6.39 | Aligned cell at load 23, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.39.1 | aligned_mean bounds the linear fee at load 23, width 64 | 1.6.6.39 | 6 | astra-w23 | low | S |
| 1.6.6.39.2 | aligned_fee bounds the true direct fee at load 23, width 64 | 1.6.6.39 | 6 | astra-w23 | low | S |
| 1.6.6.40 | Aligned cell at load 24, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.40.1 | aligned_mean bounds the linear fee at load 24, width 64 | 1.6.6.40 | 6 | astra-w23 | low | S |
| 1.6.6.40.2 | aligned_fee bounds the true direct fee at load 24, width 64 | 1.6.6.40 | 6 | astra-w23 | low | S |
| 1.6.6.41 | Aligned cell at load 25, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.41.1 | aligned_mean bounds the linear fee at load 25, width 64 | 1.6.6.41 | 6 | astra-w23 | low | S |
| 1.6.6.41.2 | aligned_fee bounds the true direct fee at load 25, width 64 | 1.6.6.41 | 6 | astra-w23 | low | S |
| 1.6.6.42 | Aligned cell at load 26, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.42.1 | aligned_mean bounds the linear fee at load 26, width 64 | 1.6.6.42 | 6 | astra-w23 | low | S |
| 1.6.6.42.2 | aligned_fee bounds the true direct fee at load 26, width 64 | 1.6.6.42 | 6 | astra-w23 | low | S |
| 1.6.6.43 | Aligned cell at load 27, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.43.1 | aligned_mean bounds the linear fee at load 27, width 64 | 1.6.6.43 | 6 | astra-w23 | low | S |
| 1.6.6.43.2 | aligned_fee bounds the true direct fee at load 27, width 64 | 1.6.6.43 | 6 | astra-w23 | low | S |
| 1.6.6.44 | Aligned cell at load 28, width 64 uses the direct table bounds | 1.6.6 | 6 | astra-w23 | low | S |
| 1.6.6.44.1 | aligned_mean bounds the linear fee at load 28, width 64 | 1.6.6.44 | 6 | astra-w23 | low | S |
| 1.6.6.44.2 | aligned_fee bounds the true direct fee at load 28, width 64 | 1.6.6.44 | 6 | astra-w23 | low | S |
| 1.6.7 | Derive the supported hGV2 bound for the built bank via QuietHGVFinal.hGV2_final | 1.6 | 6 | astra-w23 | low | S |
| 1.6.7.1 | Bound the flat guard fee by guardFee_flat | 1.6.7 | 6 | astra-w23 | low | S |
| 1.6.7.2 | Bound the witness cost | 1.6.7 | 6 | astra-w23 | low | S |
| 1.6.7.3 | Bound the fill cost | 1.6.7 | 6 | astra-w23 | low | S |
| 1.6.7.4 | Transport runs by bridge_run | 1.6.7 | 6 | astra-w23 | low | S |
| 1.6.7.5 | Bound the pending kind counts | 1.6.7 | 6 | astra-w23 | low | S |
| 1.6.7.6 | Apply the supported cell guard fee | 1.6.7 | 6 | astra-w23 | low | S |
| 1.6.7.7 | Sum slot masses | 1.6.7 | 6 | astra-w23 | low | S |
| 1.7 | Close the conditional root in SecurityClose2752 on the final main revision | 1 | 0 | astra-w23 | low | S |

## 2. Physical cache and menu

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 2 | Physical cache and menu for the installed reader, including success transport to lookup and to compatible signing trials | 1.1 | 1 | astra-w19 | high | L |
| 2.1 | Supply TraceReady for poolFields and GrantData.trace at every active member, or replace its quantifier with a sufficient trial-relative one | 2 | 0 | astra-w19 | high | L |
| 2.1.1 | SignedRow.controlReplay equates ordinary and installed trial results at each place | 2.1 | 5 | astra-w19 | low | S |
| 2.1.1.1 | Active case applies Plan.transfer to the covered path and the two evaluation equalities | 2.1.1 | 5 | astra-w19 | low | S |
| 2.1.1.1.1 | At a stop compute the same result, at ask rewrite the present entry and recurse on its continuation | 2.1.1.1 | 5 | astra-w19 | low | S |
| 2.1.1.1.2 | ReplayLive gives every degree at every present rank from live visits and recorded reads (W22) | 2.1.1.1 | 5 | astra-w19 | low | S |
| 2.1.1.2 | Inactive case rewrites the whole vector using inactiveVector (W22) | 2.1.1 | 5 | astra-w19 | low | S |
| 2.1.1.2.1 | attachedExpanded instantiates the gate at the usable carrier point (W22) | 2.1.1.2 | 5 | astra-w19 | low | S |
| 2.1.1.2.2 | lastKeeps preserves the installed queries on D (W22) | 2.1.1.2 | 5 | astra-w19 | low | S |
| 2.1.1.2.3 | RecordsLeaf covers every inactive row at the index (W22) | 2.1.1.2 | 5 | astra-w19 | low | S |
| 2.1.1.3 | Instantiate the domain and draw hypotheses from the grant construction (W22) | 2.1.1 | 5 | astra-w19 | low | S |
| 2.1.1.3.1 | Bank.book lies in D for physical menu queries | 2.1.1.3 | 1 | astra-w19 | low | S |
| 2.1.1.3.2 | All installation requests at every key and bit lie in D | 2.1.1.3 | 1 | astra-w19 | low | S |
| 2.1.1.3.3 | trialSites lies in D and back supplies the local pool extensions | 2.1.1.3 | 1 | astra-w19 | low | S |
| 2.1.1.3.4 | examinedVisits supplies LiveVisits for grantInput | 2.1.1.3 | 5 | astra-w19 | low | S |
| 2.1.2 | Construct a finite Plan from stability of resultAt on physical completions | 2.1 | 1 | astra-w19 | med | M |
| 2.1.2.1 | Active gives success and a realizing reading by projecting the cache predicate | 2.1.2 | 5 | astra-w19 | low | S |
| 2.1.2.2 | Enumerate the present coordinates of the chosen realization | 2.1.2 | 1 | astra-w19 | low | S |
| 2.1.2.2.1 | Compute the finite dependent index set of owners, six sites, bounded ranks and eight degrees | 2.1.2.2 | 1 | astra-w19 | low | S |
| 2.1.2.3 | Test those coordinates in order and return the original result on a full match | 2.1.2 | 1 | astra-w19 | low | S |
| 2.1.2.3.1 | Compute covered recursively on the matching branch and evaluate run at the ordinary vector | 2.1.2.3 | 1 | astra-w19 | low | S |
| 2.1.2.4 | On a mismatch evaluate resultAt by a full finite read of the new table | 2.1.2 | 1 | astra-w19 | low | M |
| 2.1.2.4.1 | Reconstruct the table by point updates and check each coordinate at its last write | 2.1.2.4 | 1 | astra-w19 | low | S |
| 2.1.2.5 | On a full match prove success and chosen controls unchanged for every physical completion | 2.1.2 | 0 | astra-w19 | high | L |
| 2.1.2.5.1 | Transfer existence of a realization to the completed vector while preserving the reached branch | 2.1.2.5 | 0 | astra-w19 | high | L |
| 2.1.2.5.2 | Show the independently chosen completion witness gives that branch, or change the selector | 2.1.2.5 | 0 | astra-w19 | high | L |
| 2.1.2.5.3 | Resolve different upper carries, owner draws and secrets in witnesses with only present labels fixed | 2.1.2.5 | 0 | astra-w19 | high | L |
| 2.1.2.5.4 | If necessary restrict to compatible usable trials and reprove the active case of controlReplay | 2.1.2.5 | 1 | astra-w19 | high | M |
| 2.1.2.5.5 | For the restricted version join two actual trials through one admissible completion without assuming either selector stable | 2.1.2.5 | 0 | astra-w19 | high | L |
| 2.1.3 | Recover Installed.Controls from equality of resultAt by splitting the two success predicates | 2.1 | 5 | astra-w19 | low | S |
| 2.1.3.1 | Compute none versus some and inject the product of the present function and rank picks | 2.1.3 | 5 | astra-w19 | low | S |
| 2.1.4 | Exclude the earlier quantifier over all abstract arrays from this proof | 2.1 | 3 | astra-w19 | low | S |
| 2.1.4.1 | stepOne forces equal degree-one labels from equal starting labels at a common site | 2.1.4 | 5 | astra-w19 | low | S |
| 2.1.4.1.1 | Evaluate the half and quarter trail at degrees zero and one | 2.1.4.1 | 5 | astra-w19 | low | S |
| 2.1.4.2 | impossibleStep rules out a realization if those successors differ | 2.1.4 | 5 | astra-w19 | low | S |
| 2.1.4.2.1 | Set one absent initial rank equal to a present rank and flip only its successor | 2.1.4.2 | 3 | astra-w19 | low | S |
| 2.1.5 | Exclude arbitrary witness choice as a purely abstract consequence of live agreement | 2.1 | 3 | astra-w19 | low | S |
| 2.1.5.1 | Compute the two picks when a third unread bit chooses between two present ranks, a toy example only | 2.1.5 | 3 | astra-w19 | low | S |
| 2.2 | Supply physical cache data and conditional menu agreement for CacheEvidence | 2 | 5 | astra-w19 | med | S |
| 2.2.1 | Cache.install supplies the five Supplied fields by projection | 2.2 | 5 | astra-w19 | low | S |
| 2.2.1.1 | Compute profile from the base profile | 2.2.1 | 5 | astra-w19 | low | S |
| 2.2.1.2 | Compute cap from the base cap | 2.2.1 | 5 | astra-w19 | low | S |
| 2.2.1.3 | Compute active from success and the required label tests | 2.2.1 | 5 | astra-w19 | low | S |
| 2.2.1.4 | Compute visits as Cache.examined | 2.2.1 | 5 | astra-w19 | low | S |
| 2.2.1.5 | Compute hidden by checking slot validity and the hide predicate | 2.2.1 | 5 | astra-w19 | low | S |
| 2.2.2 | For two usable draws with common base and answers away from p supply Agrees at active z distinct from p | 2.2 | 5 | astra-w19 | med | S |
| 2.2.2.1 | Compare success by the first component of Controls from 2.1 | 2.2.2 | 5 | astra-w19 | low | S |
| 2.2.2.2 | Compare ordered labels at each slot using matching live rank sets and ReplayLive on each trial | 2.2.2 | 5 | astra-w19 | med | S |
| 2.2.2.2.1 | Compute lookupAt by injectivity of packed position | 2.2.2.2 | 5 | astra-w19 | low | S |
| 2.2.2.2.2 | observedFst and Block.labels_at enumerate precisely the ordered present values | 2.2.2.2 | 5 | astra-w19 | low | S |
| 2.2.2.2.3 | Identify the two trial label arrays on the shared slots using the base and away agreement (W22) | 2.2.2.2 | 5 | astra-w19 | med | S |
| 2.2.2.3 | Compare chosen labels via equality of picks and the matching selected value | 2.2.2 | 5 | astra-w19 | low | S |
| 2.2.2.3.1 | chosenAt and chosenMem project the selected present label from the same reading | 2.2.2.3 | 5 | astra-w19 | low | S |
| 2.2.2.4 | For every history and slot compare hide by grant hiding (W22) | 2.2.2 | 5 | astra-w19 | med | S |
| 2.2.2.4.1 | poolFields transports raw, release, profile and cap using memberRaw and memberTape (W22) | 2.2.2.4 | 5 | astra-w19 | med | S |
| 2.2.2.4.2 | Convert message site membership in D to access to the relevant answers (W22) | 2.2.2.4 | 5 | astra-w19 | low | S |
| 2.2.3 | Supplied.matchOf transports slotInfo and active status to the other menu | 2.2 | 5 | astra-w19 | low | S |
| 2.2.3.1 | Agrees.active rewrites success and labels | 2.2.3 | 5 | astra-w19 | low | S |
| 2.2.3.2 | Cache.live_iff reduces live to active by position injectivity | 2.2.3 | 5 | astra-w19 | low | S |
| 2.2.3.3 | Agrees.valid rewrites live, labels and chosen | 2.2.3 | 5 | astra-w19 | low | S |
| 2.2.3.4 | Agrees.picked splits the variable slot and validity tests including the fallback branch | 2.2.3 | 5 | astra-w19 | low | S |
| 2.2.4 | Give exact reader requests and examined visits on the chosen physical vector | 2.2 | 5 | astra-w19 | low | S |
| 2.2.4.1 | answerAt decodes a ring request at its packed position | 2.2.4 | 5 | astra-w19 | low | S |
| 2.2.4.2 | validAt checks column membership and a selected value | 2.2.4 | 5 | astra-w19 | low | S |
| 2.2.4.3 | unary_mem computes membership for a positive degree | 2.2.4 | 5 | astra-w19 | low | S |
| 2.2.4.4 | binary_iff computes the ordered linked pair read | 2.2.4 | 5 | astra-w19 | low | S |
| 2.2.4.5 | Cache.visits combines OtherVisits with fixed and variable slot cases | 2.2.4 | 5 | astra-w19 | low | S |
| 2.2.4.5.1 | Compute source_eq, variable_at and fixed_at by the slot predicate | 2.2.4.5 | 5 | astra-w19 | low | S |
| 2.2.4.5.2 | Compute Cache.one and Cache.pair at the actual examined values | 2.2.4.5 | 5 | astra-w19 | low | S |
| 2.2.5 | Supply the physical filled slots behind each successful snapshot | 2.2 | 5 | astra-w19 | med | S |
| 2.2.5.1 | Snapshot.filled reads every present rank using its preseek operands and retained history | 2.2.5 | 5 | astra-w19 | low | S |
| 2.2.5.1.1 | For a quarter compute its cell index from the owner, side and nonce | 2.2.5.1 | 5 | astra-w19 | low | S |
| 2.2.5.1.2 | For a half use a retained pointer with both ordered child links at Width.coord | 2.2.5.1 | 5 | astra-w19 | low | S |
| 2.2.5.2 | Snapshot.realOperands identifies both initial quarter triples with physicalZeros (W22) | 2.2.5 | 5 | astra-w19 | med | S |
| 2.2.5.2.1 | signerRows gives seed and parent equations for the stored descent (W22) | 2.2.5.2 | 5 | astra-w19 | med | S |
| 2.2.5.2.2 | AllRows.replayAll and copiedLabel recover all row-two operands (W22 and W12) | 2.2.5.2 | 5 | astra-w19 | med | S |
| 2.2.5.2.3 | physicalRowZeros computes the two limb projections and the high limb bound | 2.2.5.2 | 5 | astra-w19 | low | S |
| 2.2.5.3 | quarterRank gives AtRank from the operands and chain header | 2.2.5 | 5 | astra-w19 | low | S |
| 2.2.5.3.1 | Evaluate the site, right high limb bound and starting binary input at the rank | 2.2.5.3 | 5 | astra-w19 | low | S |
| 2.2.5.4 | halfRank gives AtRank from both stored quarter nodes and the half nonce | 2.2.5 | 5 | astra-w19 | low | S |
| 2.2.5.4.1 | Evaluate the ordered child coordinates and join their terminal nodes | 2.2.5.4 | 5 | astra-w19 | low | S |
| 2.2.5.5 | Fill.stored recovers every requested degree by replaying its chain | 2.2.5 | 5 | astra-w19 | low | S |
| 2.2.5.5.1 | Compute walk_zero, walk_top and walk_next from the definition of the saved walk | 2.2.5.5 | 5 | astra-w19 | low | S |
| 2.2.5.5.2 | Induct on the degree with node_top and node_next to obtain node_eq | 2.2.5.5 | 5 | astra-w19 | low | S |
| 2.2.5.6 | AtRank.transfer preserves a live fill across two hashes with LocalReads | 2.2.5 | 5 | astra-w19 | low | S |
| 2.2.5.6.1 | readsOff restricts away agreement to a distinct leaf | 2.2.5.6 | 5 | astra-w19 | low | S |
| 2.2.5.6.2 | AtSite.chainHeader and Chain.allowed place each chain call in Bank.book | 2.2.5.6 | 5 | astra-w19 | low | S |
| 2.2.5.6.3 | replayAt applies answer equality at every called query | 2.2.5.6 | 5 | astra-w19 | low | S |
| 2.3 | From an actual ReturnedOffer recover the successful physical snapshot and its picked ranks | 2 | 5 | astra-w19 | med | S |
| 2.3.1 | snapshotOfReturned constructs Realized and ForPaid with the very same paid record | 2.3 | 5 | astra-w19 | low | S |
| 2.3.1.1 | ReturnedOffer.keptHead supplies the retained opening at the selected callback (W12) | 2.3.1 | 5 | astra-w19 | low | S |
| 2.3.1.2 | Obtain History and OrdinaryRows from OwnerView.origins and the logged first seek | 2.3.1 | 5 | astra-w19 | low | S |
| 2.3.1.3 | Compute header as 256 times Packets.pos plus 231 without 64-bit wrap | 2.3.1 | 5 | astra-w19 | low | S |
| 2.3.1.4 | snapshotSize compares owner counts using the three possible heights | 2.3.1 | 5 | astra-w19 | low | S |
| 2.3.2 | ReturnedOffer.pairedHit extracts the physical and model returns from a single launch | 2.3 | 5 | astra-w19 | med | S |
| 2.3.2.1 | firstSeeksWithRows derives the front and ordinary rows from Launch and RingCut.facts (W12) | 2.3.2 | 5 | astra-w19 | med | S |
| 2.3.2.2 | Live.pairedSeeksHit returns a paired success or simultaneous retries in budget | 2.3.2 | 5 | astra-w19 | med | S |
| 2.3.2.2.1 | Front.cross uses the same front and startupBanksOfPaid on the diagonal | 2.3.2.2 | 5 | astra-w19 | low | S |
| 2.3.2.2.2 | initialBudget applies the suffix induction of 2.5 to the initial paired inventory | 2.3.2.2 | 5 | astra-w19 | med | S |
| 2.3.2.2.3 | Evaluate initial rank and credits under both cycle bounds | 2.3.2.2 | 5 | astra-w19 | low | S |
| 2.3.2.3 | A physical success excludes the retry arm | 2.3.2 | 5 | astra-w19 | low | S |
| 2.3.2.3.1 | Compose the selected prefix with packed and the retry prefix with ownerCut | 2.3.2.3 | 5 | astra-w19 | low | S |
| 2.3.2.3.2 | sameOwnerEnd compares endpoints at the sum of the two prefix lengths | 2.3.2.3 | 5 | astra-w19 | low | S |
| 2.3.2.3.3 | Evaluate issued at the packed and log endpoints to get opposite booleans | 2.3.2.3 | 5 | astra-w19 | low | S |
| 2.3.2.4 | typedUnique identifies the original selected state with the paired successful state | 2.3.2 | 5 | astra-w19 | med | S |
| 2.3.2.4.1 | Compare two prefix lengths by totality and observe the shorter endpoint | 2.3.2.4 | 5 | astra-w19 | low | S |
| 2.3.2.4.2 | noLaterTyped excludes a second typed return within the dry packing suffix | 2.3.2.4 | 5 | astra-w19 | med | S |
| 2.3.2.4.2.1 | FinalDry checks every intermediate program counter against the successful return address | 2.3.2.4.2 | 5 | astra-w19 | med | S |
| 2.3.2.4.2.2 | At and after the packed stop compute the unchanged endpoint | 2.3.2.4.2 | 5 | astra-w19 | low | S |
| 2.3.2.5 | ModelRun composes jump, permittedRun and the successful right suffix | 2.3.2 | 5 | astra-w19 | low | S |
| 2.3.2.5.1 | Compute 1 + 33688579 = 33688580 and retain 84845 cycles for packing | 2.3.2.5 | 5 | astra-w19 | low | S |
| 2.3.3 | Build actual cache History through all owner visits and retries | 2.3 | 5 | astra-w19 | med | S |
| 2.3.3.1 | History.empty sets the retained slot set to empty with initial copy equations | 2.3.3 | 5 | astra-w19 | low | S |
| 2.3.3.2 | Quarter births record the ordered input pair, nonce and unary walk | 2.3.3 | 5 | astra-w19 | med | S |
| 2.3.3.2.1 | coldRunBorn identifies the writes of a cold quarter and its stored mark | 2.3.3.2 | 5 | astra-w19 | med | S |
| 2.3.3.2.2 | pairedBorn reuses a warm slot or extends the cold history | 2.3.3.2 | 5 | astra-w19 | low | S |
| 2.3.3.2.3 | specSaved and specEnd identify the saved node and the terminal chain word | 2.3.3.2 | 5 | astra-w19 | low | S |
| 2.3.3.3 | Half births retain both live quarter pointers and the half walk | 2.3.3 | 5 | astra-w19 | med | S |
| 2.3.3.3.1 | linkBothBorn writes the two quarter addresses into the half record | 2.3.3.3 | 5 | astra-w19 | low | S |
| 2.3.3.3.2 | completeBorn connects the half input and nonce to its terminal node | 2.3.3.3 | 5 | astra-w19 | low | S |
| 2.3.3.3.3 | fillBothBorn treats the cold and warm branches with the corresponding history | 2.3.3.3 | 5 | astra-w19 | med | S |
| 2.3.3.4 | Preserve the history through a complete owner turn | 2.3.3 | 5 | astra-w19 | med | S |
| 2.3.3.4.1 | turnBorn and bothBorn sequence the two side routes | 2.3.3.4 | 5 | astra-w19 | low | S |
| 2.3.3.4.2 | routeBorn and runBorn preserve the selected root pair through an append | 2.3.3.4 | 5 | astra-w19 | med | S |
| 2.3.3.4.3 | Growth.fresh updates one slot and otherSlots proves disjointness | 2.3.3.4 | 5 | astra-w19 | low | S |
| 2.3.3.4.4 | History.weaken, History.move and Growth.trans compose preserved inputs and live slots | 2.3.3.4 | 5 | astra-w19 | low | S |
| 2.3.3.5 | History.quarterStored and History.halfStored recover the exact loaded triples at the hit | 2.3.3 | 5 | astra-w19 | low | S |
| 2.3.3.5.1 | Compute quarterUnique, halfUnique and distinctSlots from the address offsets | 2.3.3.5 | 5 | astra-w19 | low | S |
| 2.3.3.5.2 | Transport degree and menu words with copyDegrees and copyMenu | 2.3.3.5 | 5 | astra-w19 | low | S |
| 2.3.3.5.3 | linkedReads and copyLoad preserve loads through child addresses | 2.3.3.5 | 5 | astra-w19 | low | S |
| 2.3.4 | Snapshot.selectedRank proves every chosen pointer has a present in-range rank | 2.3 | 5 | astra-w19 | med | S |
| 2.3.4.1 | OwnerView.allPairs recovers the occupied children down to both owner tips | 2.3.4 | 5 | astra-w19 | med | S |
| 2.3.4.1.1 | PairAt.choose evaluates the next branch of the observed path | 2.3.4.1 | 5 | astra-w19 | low | S |
| 2.3.4.1.2 | OwnerView.halfRecord supplies the live pointer, table byte and birth index | 2.3.4.1 | 5 | astra-w19 | med | S |
| 2.3.4.2 | Bound the selected half nonce by the exact width | 2.3.4 | 5 | astra-w19 | med | S |
| 2.3.4.2.1 | allocatedTips computes the 616, 274 and 211 tip limits from the last heap row | 2.3.4.2 | 5 | astra-w19 | low | S |
| 2.3.4.2.2 | Spacing.move preserves those interval endpoints under heap updates | 2.3.4.2 | 5 | astra-w19 | low | S |
| 2.3.4.2.3 | SquareTable.bound17 checks the first 548 bytes for width 32 | 2.3.4.2 | 5 | astra-w19 | low | S |
| 2.3.4.2.4 | SquareTable.bound15 checks the first 422 bytes for width 64 | 2.3.4.2 | 5 | astra-w19 | low | S |
| 2.3.4.2.5 | For width 16 use the Fin 25 bound directly | 2.3.4.2 | 5 | astra-w19 | low | S |
| 2.3.4.2.6 | Front.tableHigh and KeptCopy.tableHigh preserve the initial table at each load | 2.3.4.2 | 5 | astra-w19 | low | S |
| 2.3.4.3 | History.squareChildren and linkedOfRecord identify the two child slots at that rank | 2.3.4 | 5 | astra-w19 | med | S |
| 2.3.4.3.1 | Compute both square table coordinates and check their child widths | 2.3.4.3 | 5 | astra-w19 | low | S |
| 2.3.4.4 | covered, pickExists and pickMatches supply present and pointer agreement for all six sites | 2.3.4 | 5 | astra-w19 | low | S |
| 2.3.4.4.1 | Evaluate matchesPointer separately for a half pointer and each of its quarter children | 2.3.4.4 | 5 | astra-w19 | low | S |
| 2.3.5 | Relate exact model traces to snapshot flags and controls | 2.3 | 5 | astra-w19 | low | S |
| 2.3.5.1 | Snapshot.ForPaid.peer obtains the same paid return from CallbackAt.peer | 2.3.5 | 5 | astra-w19 | low | S |
| 2.3.5.1.1 | PeerView.flags reads the cached hot bits via Book.cache | 2.3.5.1 | 5 | astra-w19 | low | S |
| 2.3.5.1.2 | PeerView.links and copied transport live child pointers using paired records | 2.3.5.1 | 5 | astra-w19 | low | S |
| 2.3.5.1.3 | PeerView.observedAt and halfAt transport both selected roots | 2.3.5.1 | 5 | astra-w19 | low | S |
| 2.3.5.2 | typedOnCommon compares typed prefixes from equal starts and agreeing intersection queries | 2.3.5 | 5 | astra-w19 | med | S |
| 2.3.5.2.1 | Apply replay_glue to both traces, then typedUnique from 2.3.2.4 | 2.3.5.2 | 5 | astra-w19 | low | S |
| 2.3.5.3 | controlOfTraces and controlOfModel convert equal returns to SameControl | 2.3.5 | 5 | astra-w19 | low | S |
| 2.3.5.3.1 | hot_iff gives membership at every slot and SameFlags.link identifies both child links | 2.3.5.3 | 5 | astra-w19 | low | S |
| 2.3.5.3.2 | presentEq compares existential half links and quarter membership | 2.3.5.3 | 5 | astra-w19 | low | S |
| 2.3.5.3.3 | matchesEq and pickEq compare the two selected pointer predicates and their choices | 2.3.5.3 | 5 | astra-w19 | low | S |
| 2.4 | Transfer a successful normalized shot across compatible secrets under the hypotheses of 5.7.1 | 2 | 0 | astra-w19 | high | L |
| 2.4.1 | Obtain both paid records at index zero with the same message, digest and place | 2.4 | 1 | astra-w19 | med | M |
| 2.4.1.1 | firstPaid uses the successful root, chosen digest and firstHash reveal (W21) | 2.4.1 | 5 | astra-w19 | low | S |
| 2.4.1.2 | shot_iff converts exact HasOffer to existence of a Shot and back | 2.4.1 | 5 | astra-w19 | low | S |
| 2.4.1.2.1 | Project CallbackAt.run or use snapshotOfReturned at the given place | 2.4.1.2 | 5 | astra-w19 | low | S |
| 2.4.1.3 | Use first-trial top banks and actual launch prefixes to split the two restricted visits | 2.4.1 | 1 | astra-w19 | med | S |
| 2.4.2 | Obtain common upper success and carry across secrets from 5.7.2 | 2.4 | 0 | astra-w19 | high | L |
| 2.4.2.1 | Transfer the HT3 decision and its carry across the two compatible records | 2.4.2 | 0 | astra-w19 | high | L |
| 2.4.2.2 | Transfer the HT2 decision and carry given the HT3 output | 2.4.2 | 0 | astra-w19 | high | L |
| 2.4.2.3 | Transfer the HT1 decision and carry given the HT2 output | 2.4.2 | 0 | astra-w19 | high | L |
| 2.4.3 | Construct a synchronized owner induction with two answer functions | 2.4 | 1 | astra-w19 | high | L |
| 2.4.3.1 | Equalize the public counters, target, header and heap layout by 2.5 | 2.4.3 | 1 | astra-w19 | med | M |
| 2.4.3.2 | Obtain the required ordinary operands at each reached tip from compatible presecret data | 2.4.3 | 0 | astra-w19 | high | L |
| 2.4.3.2.1 | Establish the same physical zero projections without assuming equality of secret-key words | 2.4.3.2 | 0 | astra-w19 | high | L |
| 2.4.3.2.2 | Show the projected equality suffices for all actual machine load widths | 2.4.3.2 | 0 | astra-w19 | high | M |
| 2.4.3.3 | Replace unrestricted same-hash transitions by checks on exactly reached menu cells | 2.4.3 | 0 | astra-w19 | high | L |
| 2.4.3.3.1 | Relate the chosen presecret present ranks to those reached by this specific left shot | 2.4.3.3 | 0 | astra-w19 | high | L |
| 2.4.3.3.2 | For a cold quarter synchronize the two binary operands and each unary degree | 2.4.3.3 | 1 | astra-w19 | med | M |
| 2.4.3.3.3 | For a cold half synchronize the two ordered child nodes and each unary degree | 2.4.3.3 | 1 | astra-w19 | med | M |
| 2.4.3.3.4 | Preserve pointers and loaded values when either side revisits a warm record | 2.4.3.3 | 1 | astra-w19 | med | M |
| 2.4.3.3.5 | Account for all failed and discarded probes, including reads absent from the final retained set | 2.4.3.3 | 0 | astra-w19 | high | L |
| 2.4.3.4 | Preserve search order and bucket traversal across the two installations | 2.4.3 | 1 | astra-w19 | med | L |
| 2.4.3.4.1 | Synchronize each match index, link and counted insertion | 2.4.3.4 | 1 | astra-w19 | med | M |
| 2.4.3.4.2 | Synchronize full nodes, exhausted buckets and parent resume addresses | 2.4.3.4 | 1 | astra-w19 | med | M |
| 2.4.3.5 | Transfer every offer decision including rejection and retry | 2.4.3 | 1 | astra-w19 | med | M |
| 2.4.3.5.1 | OfferAt.allowed classifies the callback query by leaf and tag | 2.4.3.5 | 5 | astra-w19 | low | S |
| 2.4.3.5.2 | DirectGate.read gives tag-four equality at both failed and successful offers (5.7.3) | 2.4.3.5 | 5 | astra-w19 | med | S |
| 2.4.3.5.3 | Compute the same status from equal target, replies and padding, then compare veto and count | 2.4.3.5 | 1 | astra-w19 | med | S |
| 2.4.3.6 | Prove the two-hash suffix respects both cycle budgets | 2.4.3 | 1 | astra-w19 | med | M |
| 2.4.3.6.1 | Recheck the descent and resume inequalities for the common rank and slot count | 2.4.3.6 | 1 | astra-w19 | med | S |
| 2.4.4 | Exclude the retry branch on the right by the successful left endpoint | 2.4 | 1 | astra-w19 | med | M |
| 2.4.4.1 | Apply the disjoint endpoint calculation of 2.3.2.3 to the paired suffix | 2.4.4 | 1 | astra-w19 | med | S |
| 2.4.4.2 | Pack the right typed state and convert its issued model result to a right Shot | 2.4.4 | 1 | astra-w19 | med | S |
| 2.4.5 | Reconcile this comparison with the narrower Source.Fits hypotheses at the caller in 5.7.1 | 2.4 | 0 | astra-w19 | high | M |
| 2.4.5.1 | Derive all live-read agreements from both Fits proofs, kept places and the normalized receipt | 2.4.5 | 0 | astra-w19 | high | M |
| 2.5 | A5.offerAcrossCut transfers HasOffer in both directions at the same key, place and upper carry with equal permitted replies | 2 | 1 | astra-w19 | med | L |
| 2.5.1 | Obtain first seeks from the two Launch and RingCut records | 2.5 | 1 | astra-w19 | med | M |
| 2.5.1.1 | Evaluate RingCut.facts for each launch to obtain nextReady, three true flags and arrival | 2.5.1 | 5 | astra-w19 | low | S |
| 2.5.1.2 | Apply firstSeeksWithRows separately, keeping the two physical starts and two model starts | 2.5.1 | 5 | astra-w19 | med | S |
| 2.5.1.3 | Use place equality to rewrite the right height and packet address | 2.5.1 | 1 | astra-w19 | low | S |
| 2.5.2 | Pair the left physical first seek with the other digest's model first seek | 2.5 | 1 | astra-w19 | med | M |
| 2.5.2.1 | Derive OfferBase from the common tag, packed position and target | 2.5.2 | 1 | astra-w19 | low | S |
| 2.5.2.1.1 | Front.offers computes the two header words from the ring coordinates | 2.5.2.1 | 5 | astra-w19 | low | S |
| 2.5.2.1.2 | Use AtSeek.saved at 0x18f0 and Front.target to compare the two target words | 2.5.2.1 | 1 | astra-w19 | low | S |
| 2.5.2.2 | Build InitialPair from independent SearchStart.installed records | 2.5.2 | 1 | astra-w19 | med | M |
| 2.5.2.2.1 | Apply paired and alike to the two ready frames and compare limits and moduli | 2.5.2.2 | 1 | astra-w19 | low | S |
| 2.5.2.2.2 | Read the zero cursors and both 64-entry empty head arrays | 2.5.2.2 | 1 | astra-w19 | low | S |
| 2.5.2.2.3 | Compute addresses 0x2008 and 0x100008 from the common packet word | 2.5.2.2 | 1 | astra-w19 | low | S |
| 2.5.2.3 | Establish Held at the two starts from fresh counters, preserved tables and reflexive frames | 2.5.2 | 1 | astra-w19 | low | S |
| 2.5.2.3.1 | Compare counts, pads and the initial strict bound of 14 | 2.5.2.3 | 1 | astra-w19 | low | S |
| 2.5.2.4 | Build Both and Seeking at the root with separate vacant and fixed records | 2.5.2 | 1 | astra-w19 | med | M |
| 2.5.2.4.1 | Use Cache.empty and Origins.empty with the left OrdinaryRows | 2.5.2.4 | 1 | astra-w19 | low | S |
| 2.5.2.4.2 | Combine firstFixed headers, root modulus, paired directories and zero live counts | 2.5.2.4 | 1 | astra-w19 | low | S |
| 2.5.2.4.3 | Supply both root PCs, pointers, spacing, initial resting states and control words | 2.5.2.4 | 1 | astra-w19 | low | S |
| 2.5.2.4.4 | Supply MenuData from SameLabels, common high memory and right-side degree bytes | 2.5.2.4 | 1 | astra-w19 | med | S |
| 2.5.3 | Equalize the owner menu inputs across messages, digest paths and salts | 2.5 | 1 | astra-w19 | med | L |
| 2.5.3.1 | Prove Stores.Menu.High across different initial messages | 2.5.3 | 1 | astra-w19 | med | M |
| 2.5.3.1.1 | Each Front.tableHigh recovers the sign input table and each isolated frame preserves it | 2.5.3.1 | 5 | astra-w19 | low | S |
| 2.5.3.1.2 | Compute independence of all installed bytes above 0xff6000 from the message | 2.5.3.1 | 1 | astra-w19 | med | S |
| 2.5.3.2 | Obtain SameLabels on all first-seek row-two lanes before knowing right success | 2.5.3 | 1 | astra-w19 | med | L |
| 2.5.3.2.1 | Derive accepted digest, place, depth and tag from Paid.selected without a retained signature | 2.5.3.2 | 1 | astra-w19 | med | M |
| 2.5.3.2.2 | Reprove RowRead.params from the launch and metadata words without Retained | 2.5.3.2 | 1 | astra-w19 | med | M |
| 2.5.3.2.3 | For two hashes compare the allowed seed reads at the shared key and place | 2.5.3.2 | 1 | astra-w19 | med | M |
| 2.5.3.2.4 | For two hashes compare each parent request, close operation and projected limb | 2.5.3.2 | 1 | astra-w19 | med | M |
| 2.5.3.2.5 | Replay the two DescentLogs separately through the common row-two node array | 2.5.3.2 | 1 | astra-w19 | med | S |
| 2.5.3.2.6 | Check exact word equality at each Row2.Lane including any bits discarded by projection | 2.5.3.2 | 0 | astra-w19 | med | M |
| 2.5.3.2.7 | SameLabels.move transports the copied labels through each kept suffix | 2.5.3.2 | 5 | astra-w19 | low | S |
| 2.5.4 | Live.progress compares owner suffixes with distinct digest paths under one answer function | 2.5 | 5 | astra-w19 | med | S |
| 2.5.4.1 | Cross packs the two fronts, shared OfferBase, position and right startup bank | 2.5.4 | 5 | astra-w19 | low | S |
| 2.5.4.2 | Strong induction on Reserve.rank covers every Boundary | 2.5.4 | 5 | astra-w19 | med | S |
| 2.5.4.2.1 | Split each seek by full versus room, then inner versus tip | 2.5.4.2 | 5 | astra-w19 | low | S |
| 2.5.4.2.2 | At an idle inner node descend and decrease the rank (A5) | 2.5.4.2 | 5 | astra-w19 | med | S |
| 2.5.4.2.3 | At a paused node handle a match or resume with a smaller rank (A5) | 2.5.4.2 | 5 | astra-w19 | med | S |
| 2.5.4.2.4 | At a tip read independent menu parameters and use both OfferAt records | 2.5.4.2 | 5 | astra-w19 | med | S |
| 2.5.4.2.5 | At a full node establish the common retry cut (A5) | 2.5.4.2 | 5 | astra-w19 | med | S |
| 2.5.4.2.6 | At a fresh return follow the directory and descriptor invariants to the next cut (A5) | 2.5.4.2 | 5 | astra-w19 | med | S |
| 2.5.4.3 | Process the root bucket with paired callbacks | 2.5.4 | 5 | astra-w19 | med | S |
| 2.5.4.3.1 | Empty bucket computes the two increments and remaining budget | 2.5.4.3 | 5 | astra-w19 | low | S |
| 2.5.4.3.2 | Nonempty scan preserves the occupied roots and yields matching query words | 2.5.4.3 | 5 | astra-w19 | med | S |
| 2.5.4.3.3 | Evidence.hit derives AllReads for any right owner path with the same place | 2.5.4.3 | 5 | astra-w19 | med | S |
| 2.5.4.3.3.1 | Compute Starts from the ordered left and right suppliers | 2.5.4.3.3 | 5 | astra-w19 | low | S |
| 2.5.4.3.3.2 | Apply Book.offerReads twice after substituting the height | 2.5.4.3.3 | 5 | astra-w19 | low | S |
| 2.5.4.3.4 | Cross.offerPair synchronizes the selection, resume and retry arms | 2.5.4.3 | 5 | astra-w19 | med | S |
| 2.5.4.3.4.1 | Roots.agree compares the two occupied child words, tag, position, count, target, padding and veto | 2.5.4.3.4 | 5 | astra-w19 | low | S |
| 2.5.4.3.4.2 | Physical typed return uses its own SavedSlots, opening bounds and header | 2.5.4.3.4 | 5 | astra-w19 | med | S |
| 2.5.4.3.4.3 | Model typed return uses its own Prepared, digest path, bank and caller | 2.5.4.3.4 | 5 | astra-w19 | med | S |
| 2.5.4.3.4.4 | The resumed states copy the same position and decrease remaining slots | 2.5.4.3.4 | 5 | astra-w19 | low | S |
| 2.5.4.4 | Propagate both cycle inequalities through the rank and callback credit recurrences (A5) | 2.5.4 | 5 | astra-w19 | med | S |
| 2.5.4.4.1 | Evaluate the two branch inequalities for 84845 reserved cycles or the retry allowance | 2.5.4.4 | 5 | astra-w19 | low | S |
| 2.5.5 | Extract the second successful owner result | 2.5 | 1 | astra-w19 | med | M |
| 2.5.5.1 | Instantiate Progress.run at the mixed initial seek and weaken to the two budgets | 2.5.5 | 1 | astra-w19 | low | S |
| 2.5.5.2 | Exclude simultaneous retries by comparing the left selected prefix and endpoint | 2.5.5 | 1 | astra-w19 | med | S |
| 2.5.5.3 | Replay the right permitted suffix under the second answer function | 2.5.5 | 1 | astra-w19 | med | M |
| 2.5.5.3.1 | Compare replies at each member of the model trace using place equality | 2.5.5.3 | 1 | astra-w19 | low | S |
| 2.5.5.3.2 | Recover the same prefix endpoint, length and query list after the hash change | 2.5.5.3 | 1 | astra-w19 | med | S |
| 2.5.5.4 | Prepend the second jump and permittedRun to construct a ModelRun | 2.5.5 | 1 | astra-w19 | low | S |
| 2.5.5.5 | ModelRun.won computes r0 success by packing the typed endpoint under the cycle limit | 2.5.5 | 5 | astra-w19 | low | S |
| 2.5.5.6 | Combine the three true upper flags, launchVisit and model success to eliminate launchSplit failure | 2.5.5 | 1 | astra-w19 | med | S |
| 2.5.5.7 | Reverse the two trials and symmetrize the agreement and carry equations | 2.5.5 | 1 | astra-w19 | low | S |
| 2.5.6 | Connect fixed-key cross-message changes to the normalized lookup comparison (W21) | 2.5 | 1 | astra-w19 | med | M |
| 2.5.6.1 | ringAcross (4.5.2) gives the second upper success and carry at a fixed key (W21) | 2.5.6 | 1 | astra-w19 | med | M |
| 2.5.6.2 | Compute that every permitted owner query has tag different from three | 2.5.6 | 1 | astra-w19 | low | S |
| 2.5.6.3 | firstHash_off preserves each such answer under digest replacement | 2.5.6 | 5 | astra-w19 | low | S |
| 2.6 | Compare two fixed-key, fixed-message shots away from one changed leaf | 2 | 5 | astra-w19 | med | S |
| 2.6.1 | entryWords compares startup states, salt and digest at equal paid indices | 2.6 | 5 | astra-w19 | low | S |
| 2.6.1.1 | Evaluate common startup calls and the no-row seed, then apply nonce_index | 2.6.1 | 5 | astra-w19 | low | S |
| 2.6.2 | ownerCarryAway and modelEntryAway compare all reached upper stages | 2.6 | 5 | astra-w19 | med | S |
| 2.6.2.1 | cleanUpper rewrites the called answers by disjointness of the upper and leaf addresses | 2.6.2 | 5 | astra-w19 | low | S |
| 2.6.2.2 | Evaluate ownerStart at the shared startup, salt, digest, place and target | 2.6.2 | 5 | astra-w19 | low | S |
| 2.6.3 | hasOffer_iff equates physical success and successful restricted visit under a top bank | 2.6 | 5 | astra-w19 | low | S |
| 2.6.3.1 | ReturnedOffer.visitSuccess evaluates the three true flags and ModelRun.won | 2.6.3 | 5 | astra-w19 | low | S |
| 2.6.3.2 | paidSplit excludes the disjoint failure constructor on successful evaluation (W12) | 2.6.3 | 5 | astra-w19 | low | S |
| 2.6.4 | successAway compares acceptance and rejection using awayVisit and the two top banks | 2.6 | 5 | astra-w19 | low | S |
| 2.6.4.1 | Apply eval_eq_of_qall at the unchanged leaf, then substitute all visit arguments | 2.6.4 | 5 | astra-w19 | low | S |
| 2.6.5 | pairedFirst constructs normalized trials with the same chosen digest | 2.6 | 5 | astra-w19 | med | S |
| 2.6.5.1 | root_common transfers the root result under away agreement | 2.6.5 | 5 | astra-w19 | low | S |
| 2.6.5.2 | firstHashAway compares reveal_here and reveal_other at the common index | 2.6.5 | 5 | astra-w19 | low | S |
| 2.6.6 | firstShotControl obtains the same control for every pair of exact successful readings | 2.6 | 5 | astra-w19 | med | S |
| 2.6.6.1 | Shot.trace keeps the original paid witness and permitted trace | 2.6.6 | 5 | astra-w19 | low | S |
| 2.6.6.2 | Shot.control applies controlAway to the common entry and trace intersection | 2.6.6 | 5 | astra-w19 | low | S |
| 2.7 | Account for the physical reader contribution to the global 32 MiB and entry limits | 2 | 1 | astra-w19 | high | M |
| 2.7.1 | Direct source count at d6e732d35 for ReaderPhysical, ReaderMenu and ReaderOwner files ending 2752.lean is 53 files and 214506 bytes | 2.7 | 2 | astra-w19 | low | S |
| 2.7.2 | Trace the actual theorem closure, deduplicate shared A5, W12 and W22 dependencies and remove unused variants | 2.7 | 0 | astra-w19 | med | M |
| 2.7.3 | Package the surviving declarations and verify marginal bytes and entry count in the final submission | 2.7 | 0 | astra-w19 | high | M |
| 2.8 | Account for physical reader verification in the global ten-hour run | 2 | 0 | astra-w19 | high | M |
| 2.8.1 | Record each reachable module's elapsed time and dependencies in a clean queued run | 2.8 | 0 | astra-w19 | med | S |
| 2.8.2 | Compute schedule cost with shared dependencies counted once and any serial work included | 2.8 | 0 | astra-w19 | high | M |
| 2.9 | Check the 24 GiB per-module gate for the reachable physical reader closure | 2 | 0 | astra-w19 | med | M |
| 2.9.1 | Collect peak memory on the target verification environment for every reached module | 2.9 | 0 | astra-w19 | med | S |
| 2.9.2 | Split any failing module and recompute the affected closure, runtime and peaks | 2.9 | 0 | astra-w19 | med | M |

## 3. Heavy bill

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 3 | Close hH1 by LargePort.heavy_of_retained with 10^6 × largeBill coreHeavy ≤ 71358/100 | 1.3 | 6 | astra-w20 | low | S |
| 3.1 | sweepRetained for 78 live rows q ≥ 46 including sweepCharge | 3 | 4 | astra-w20 | med | M |
| 3.1.1 | Identify regular ∩ sweepAllowed with retained sweep histories | 3.1 | 4 | astra-w20 | low | S |
| 3.1.1.1 | Identify physical center counts at dates 0,4 and 8+4b by unfolding the hit sets | 3.1.1 | 4 | astra-w20 | low | S |
| 3.1.1.2 | Expand block_arrivals into the four outside-to-inside tests including the last turn | 3.1.1 | 4 | astra-w20 | low | S |
| 3.1.1.3 | Enumerate relative directions over four turns to rule out repeated entrances for one index | 3.1.1 | 4 | astra-w20 | med | S |
| 3.1.1.4 | Complement the four disjuncts to obtain caps 29,15,12,14 with multiplicities by index | 3.1.1 | 4 | astra-w20 | low | S |
| 3.1.2 | Price sweep histories using singleton and late forest bounds | 3.1 | 4 | astra-w20 | med | M |
| 3.1.2.1 | Specialize chronological transport in 3.3.3 with no compulsory label or first restrictions | 3.1.2 | 4 | astra-w20 | med | M |
| 3.1.2.2 | Bound all additional arrivals by the largest applicable numerator P in the block | 3.1.2 | 4 | astra-w20 | low | S |
| 3.1.2.3 | Evaluate the depth-eight demand by iterating the open-cell cap and deducting two at 35 | 3.1.2 | 4 | astra-w20 | med | S |
| 3.1.2.4 | Check the D and O indicators and the three weight-128 singletons | 3.1.2 | 4 | astra-w20 | low | S |
| 3.1.2.5 | With no singleton check Z ≥ demand and hence the dth power dominates one | 3.1.2 | 4 | astra-w20 | low | S |
| 3.1.2.6 | Enumerate ordered tuples for d=4 through q=51, d=3 through 60 and d=2 thereafter | 3.1.2 | 4 | astra-w20 | med | S |
| 3.1.2.7 | For each prescribed distinct subset check the cleared mixed-moment inequality of RetainedContact §10 | 3.1.2 | 4 | astra-w20 | med | S |
| 3.1.2.8 | Check the constant-one alternative has empty outgoing set | 3.1.2 | 4 | astra-w20 | low | S |
| 3.1.2.9 | Enumerate the complete late forest and guard without first increments | 3.1.2 | 4 | astra-w20 | med | S |
| 3.1.3 | Compute the eight disjoint exit brackets at fixed endpoint prices | 3.1 | 4 | astra-w20 | med | M |
| 3.1.3.1 | Partition adjusted exits by 1,2,3,5,8,13,20,29 with block-zero width-16 adjustment two | 3.1.3 | 4 | astra-w20 | low | S |
| 3.1.3.2 | Enumerate common target profiles and sum supported arrival pairs before exponentiation | 3.1.3 | 4 | astra-w20 | low | S |
| 3.1.3.3 | Convolve binomial survivor counts at each entering and arriving count for 16 miss subsets | 3.1.3 | 4 | astra-w20 | low | S |
| 3.1.3.4 | Check every inclusive count equals the sum of exact counts over supersets | 3.1.3 | 4 | astra-w20 | low | S |
| 3.1.3.5 | Apply mask weights at 112 bits and check the cleared denominators and factorials | 3.1.3 | 4 | astra-w20 | low | S |
| 3.1.3.6 | Filter c+m−h at both limits with permanent caps on the last two blocks | 3.1.3 | 4 | astra-w20 | low | S |
| 3.1.3.7 | Verify terminal and backward floor and ceiling inequalities at 176 bits over eleven blocks | 3.1.3 | 4 | astra-w20 | low | S |
| 3.1.3.8 | Subtract predecessor lower from current upper at the same tariff with zero lower for endpoint one | 3.1.3 | 4 | astra-w20 | low | S |
| 3.1.4 | Certify the 78 weighted sweepTicks inequalities including S(30,16) | 3.1 | 4 | astra-w20 | low | S |
| 3.1.4.1 | Sum initial weights choose(q,c)(u−1)^(q−c) over c and divide by 2^176 u^q | 3.1.4 | 4 | astra-w20 | low | S |
| 3.1.4.2 | Cross-multiply 23 width-16 targets including the narrow q=48 row | 3.1.4 | 4 | astra-w20 | low | S |
| 3.1.4.3 | Cross-multiply 27 width-32 targets including the narrow q=47 row | 3.1.4 | 4 | astra-w20 | low | S |
| 3.1.4.4 | Cross-multiply 28 width-64 targets | 3.1.4 | 4 | astra-w20 | low | S |
| 3.2 | firstRetained for 51 live rows q < 46 summing j < 26 with spillS | 3 | 4 | astra-w20 | med | M |
| 3.2.1 | Restrict the shared contact estimate 3.3 to first dates and average over targets | 3.2 | 4 | astra-w20 | med | M |
| 3.2.1.1 | Complement the physical thresholds as in 3.1.1 with caps 33,18,12,14 | 3.2.1 | 4 | astra-w20 | low | S |
| 3.2.1.2 | Instantiate first-contact selection and head prices for j=0…25 in the shared argument | 3.2.1 | 4 | astra-w20 | med | M |
| 3.2.1.3 | Enumerate supported flags and compulsory entries for every early date | 3.2.1 | 4 | astra-w20 | med | S |
| 3.2.1.4 | Apply the history bound of 3.3.3 and exact-mask sum of 3.3.4 at early dates | 3.2.1 | 4 | astra-w20 | med | M |
| 3.2.2 | Price all 51 original early rows including S(34,19) before multiplying by W | 3.2 | 4 | astra-w20 | low | S |
| 3.2.2.1 | Compute the two flag passes preserving the front indices | 3.2.2 | 4 | astra-w20 | low | S |
| 3.2.2.2 | Compute the one-change transition (VX, ZX+VY) and ordinary front term | 3.2.2 | 4 | astra-w20 | low | S |
| 3.2.2.3 | Check both endpoint contractions at 200 bits with identical bracket tariffs | 3.2.2 | 4 | astra-w20 | low | S |
| 3.2.2.4 | Cross-multiply firstOriginal against 51 weighted sums with spill included once | 3.2.2 | 4 | astra-w20 | low | S |
| 3.2.3 | Supply Recorded.Tables for the width 32 load 29 split shared with 3.3 | 3.2 | 3 | astra-w20 | med | M |
| 3.2.3.1 | Supply Tables.front for every endpoint and supported flag at j < 36 | 3.2.3 | 3 | astra-w20 | med | M |
| 3.2.3.1.1 | Convert endpoint, j, b to recorded indices and check rowB_eq | 3.2.3.1 | 3 | astra-w20 | med | S |
| 3.2.3.1.2 | Compare upperRef at 5−j to all seven front entries on scale 2^224 | 3.2.3.1 | 3 | astra-w20 | med | S |
| 3.2.3.2 | Supply Tables.middle on the same domain for every j < s < 36 | 3.2.3 | 3 | astra-w20 | med | M |
| 3.2.3.2.1 | Selection.total checks both spots plus the empty column against fee | 3.2.3.2 | 3 | astra-w20 | med | S |
| 3.2.3.2.2 | Selection.direct checks the first spot against fee × alpha 0 | 3.2.3.2 | 3 | astra-w20 | low | S |
| 3.2.3.2.3 | Selection.other checks the next spot against fee × alpha 1 | 3.2.3.2 | 3 | astra-w20 | low | S |
| 3.2.3.2.4 | Selection.marked enumerates count vectors of total one through four against Later.units | 3.2.3.2 | 3 | astra-w20 | med | S |
| 3.2.3.3 | Supply Tables.transport for each supported endpoint, date and flag | 3.2.3 | 3 | astra-w20 | med | M |
| 3.2.3.3.1 | TransportSpec.ordinary checks dates 6…45 with argument 7 and dated/32 | 3.2.3.3 | 3 | astra-w20 | med | S |
| 3.2.3.3.2 | TransportSpec.arrival checks dates 6…43 for four indices with argument 2i+1 and arrive/32 | 3.2.3.3 | 3 | astra-w20 | med | S |
| 3.2.3.3.3 | TransportSpec.guard checks both flags at 44 with arguments 7 and 3 | 3.2.3.3 | 3 | astra-w20 | med | S |
| 3.2.3.4 | Combine words_complete with Concrete.physical_of_tables for early_of_tables | 3.2.3 | 5 | astra-w20 | low | S |
| 3.2.3.4.1 | Evaluate threshold_dates by coverage lookup for each s < 36 | 3.2.3.4 | 5 | astra-w20 | low | S |
| 3.2.3.4.2 | Evaluate Words.complete at 206,207,208,209,211,214,217,220,224,225,227 | 3.2.3.4 | 5 | astra-w20 | low | S |
| 3.2.3.4.3 | Instantiate concrete_funding with he, hj, hb and the tests in 3.2.3.1–3 | 3.2.3.4 | 5 | astra-w20 | med | S |
| 3.2.3.4.4 | Apply histories_of_funding at the recorded first rate and Q29 wave | 3.2.3.4 | 5 | astra-w20 | med | S |
| 3.2.3.4.5 | Specialize physical_of_priced to width 32 with j < 36 | 3.2.3.4 | 5 | astra-w20 | med | S |
| 3.2.3.5 | Combine words_complete with Concrete.physical_of_tables for middle_of_tables | 3.2.3 | 5 | astra-w20 | low | S |
| 3.2.3.5.1 | Extract j < 36 from membership in Ico 26 36 | 3.2.3.5 | 5 | astra-w20 | low | S |
| 3.2.3.5.2 | Reuse the five shared inputs in 3.2.3.4 at the middle quote indices | 3.2.3.5 | 5 | astra-w20 | med | S |
| 3.2.4 | Pass from firstOriginal to firstPrice by saving 1518252 ticks in the split cell | 3.2 | 4 | astra-w20 | low | S |
| 3.2.4.1 | Match all brackets except (3,5] term for term in the early quote | 3.2.4 | 4 | astra-w20 | low | S |
| 3.2.4.2 | Check old early (3,5] lower ≥ 4852425043877 millionths | 3.2.4 | 4 | astra-w20 | low | S |
| 3.2.4.3 | Check new early (3,4] upper ≤ 2676529055882 millionths | 3.2.4 | 4 | astra-w20 | low | S |
| 3.2.4.4 | Check new early (4,5] upper ≤ 657643661256 millionths | 3.2.4 | 4 | astra-w20 | low | S |
| 3.2.4.5 | Subtract floor of the saving from 48351916 to get 46833664 | 3.2.4 | 4 | astra-w20 | low | S |
| 3.3 | middleRetained via FirstSource.middle on j ∈ [26,36) for 51 live rows without spill | 3 | 5 | astra-w20 | med | L |
| 3.3.1 | Select the physical first deep date and its eligible timelines | 3.3 | 5 | astra-w20 | low | S |
| 3.3.1.1 | Infer 29 ≤ q ≤ 45 from live, i in range 98 and q < 46 | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.1.2 | date_partition places each allowed draw at its unique adjusted peak endpoint | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.1.2.1 | Uniform2752MarkedPartition.date_partition with the extra endpoint iff k=1 and q=29 | 3.3.1.2 | 6 | astra-w20 | low | S |
| 3.3.1.3 | Project regularity from deepAt for gate | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.1.4 | Recover Paid.prior for all earlier dates | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.1.5 | Recover Meeting.blocked at the selected date | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.1.6 | Select a canonical enumerated large arc family by flag | 3.3.1 | 5 | astra-w20 | med | S |
| 3.3.1.6.1 | Recover the finite subset of arcs by converting the enumerated list to a set | 3.3.1.6 | 5 | astra-w20 | med | S |
| 3.3.1.6.2 | Compare the ordered list of this set to the input by canonical order | 3.3.1.6 | 5 | astra-w20 | med | S |
| 3.3.1.6.3 | Filter the powerset image by enumeration and the triple membership bit | 3.3.1.6 | 5 | astra-w20 | low | S |
| 3.3.1.7 | Verify demand and length for supported first choices | 3.3.1 | 5 | astra-w20 | med | S |
| 3.3.1.7.1 | For length ≤ 5 and gaps ≤ 144 substitute windowDemand directly | 3.3.1.7 | 5 | astra-w20 | low | S |
| 3.3.1.7.2 | Otherwise compare the h=2 residual with the supremum over 2…6 then subtract 4 eta | 3.3.1.7 | 5 | astra-w20 | low | S |
| 3.3.1.7.3 | If 8 fuel < c take fuel+1 and simplify the length inequality | 3.3.1.7 | 5 | astra-w20 | low | S |
| 3.3.1.7.4 | Check zero fuel and every extension preserves i=0 or 8(i−1)<c | 3.3.1.7 | 5 | astra-w20 | low | S |
| 3.3.1.7.5 | Uniform2752LargeFirstRoute.deep_route gives a paying arc list at live load and j < 36 | 3.3.1.7 | 6 | astra-w20 | low | S |
| 3.3.1.8 | Average the pointwise inequality over assignments and targets and sum marked flags | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.1.8.1 | Expand public_sum on a singleton to check nonnegativity of each route | 3.3.1.8 | 5 | astra-w20 | low | S |
| 3.3.1.8.2 | Select the paying summand in the sum over its flag and then the sum over flags | 3.3.1.8 | 5 | astra-w20 | low | S |
| 3.3.1.8.3 | Check support inequality 7−k ≤ j+2 for every middle date | 3.3.1.8 | 5 | astra-w20 | low | S |
| 3.3.1.8.4 | Swap the two finite averages with the two-flag sum term by term | 3.3.1.8 | 5 | astra-w20 | low | S |
| 3.3.1.9 | Restrict PositionBounds to chosen timelines satisfying every block test ≤ e | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.2 | Supply RequiredBooks on each supported timeline and endpoint | 3.3 | 1 | astra-w20 | high | L |
| 3.3.2.1 | Construct Provider from liveSet for every initial subset, core, shift vector and N < 5 | 3.3.2 | 3 | astra-w20 | med | M |
| 3.3.2.1.1 | Enumerate initial labels of the entering cardinality at flag zero | 3.3.2.1 | 3 | astra-w20 | low | S |
| 3.3.2.1.2 | Restrict references to the supplied subset B of liveSet | 3.3.2.1 | 3 | astra-w20 | med | S |
| 3.3.2.1.3 | Split basic cohorts at tag zero | 3.3.2.1 | 3 | astra-w20 | med | S |
| 3.3.2.1.4 | Split positive near cohorts with no join | 3.3.2.1 | 3 | astra-w20 | med | S |
| 3.3.2.1.5 | Track the named singleton in forced cohorts | 3.3.2.1 | 3 | astra-w20 | med | S |
| 3.3.2.1.6 | Track the first one in waived cohorts | 3.3.2.1 | 3 | astra-w20 | med | S |
| 3.3.2.1.7 | Select rep only when the Paid.rows fibre T is nonempty | 3.3.2.1 | 3 | astra-w20 | low | S |
| 3.3.2.2 | Construct Offer on that representative with one common finite book | 3.3.2 | 1 | astra-w20 | high | L |
| 3.3.2.2.1 | Enumerate X by disjoint first, ordinary, arrival and guard roles with decidable equality | 3.3.2.2 | 1 | astra-w20 | high | M |
| 3.3.2.2.1.1 | Enumerate first indices by choice and pick to keep branch-specific ranks | 3.3.2.2.1 | 1 | astra-w20 | med | S |
| 3.3.2.2.1.2 | Deduplicate ordinary direct, outer and marker sites by the full site value | 3.3.2.2.1 | 1 | astra-w20 | high | S |
| 3.3.2.2.1.3 | Enumerate arrivals by block and sorted position and guards by ordinal | 3.3.2.2.1 | 1 | astra-w20 | med | S |
| 3.3.2.2.2 | Define W and its root choices on that enumeration | 3.3.2.2 | 1 | astra-w20 | high | M |
| 3.3.2.2.2.1 | Set Layout.atSite and first by case analysis on the finite sum | 3.3.2.2.2 | 1 | astra-w20 | med | S |
| 3.3.2.2.2.2 | Evaluate markers and coeff on the corresponding images | 3.3.2.2.2 | 1 | astra-w20 | med | S |
| 3.3.2.2.2.3 | Check coeff0 including subsets outside the marker family | 3.3.2.2.2 | 1 | astra-w20 | med | S |
| 3.3.2.2.2.4 | Check donor0 on every index | 3.3.2.2.2 | 1 | astra-w20 | med | S |
| 3.3.2.2.2.5 | Check Book.nn from physicalEdge nonnegativity | 3.3.2.2.2 | 1 | astra-w20 | med | S |
| 3.3.2.2.2.6 | Check Book.pos from the two height formulas | 3.3.2.2.2 | 1 | astra-w20 | med | S |
| 3.3.2.2.3 | Instantiate Inputs I and Consts K at the supported date and flag | 3.3.2.2 | 3 | astra-w20 | med | S |
| 3.3.2.2.4 | Instantiate Ledger.Vectors indexed by I.j and deductions D on X | 3.3.2.2 | 3 | astra-w20 | med | S |
| 3.3.2.2.5 | Check W.layout.first.val = j | 3.3.2.2 | 3 | astra-w20 | low | S |
| 3.3.2.2.6 | Check W.cells = c on all lists by the demand definition | 3.3.2.2 | 3 | astra-w20 | med | S |
| 3.3.2.2.7 | Check first height equals WordTariff.mass v tag | 3.3.2.2 | 3 | astra-w20 | med | S |
| 3.3.2.2.8 | Check all line heights equal Paid.unitRate at the corresponding dates | 3.3.2.2 | 3 | astra-w20 | med | S |
| 3.3.2.3 | Supply Facts for each compatible reference family on the same W | 3.3.2 | 1 | astra-w20 | high | M |
| 3.3.2.3.1 | early follows from j < 36 | 3.3.2.3 | 5 | astra-w20 | low | S |
| 3.3.2.3.2 | mode follows from the Modes premise of Offer | 3.3.2.3 | 5 | astra-w20 | low | S |
| 3.3.2.3.3 | Check own by role ownership | 3.3.2.3 | 3 | astra-w20 | med | S |
| 3.3.2.3.4 | Show listed covers every live first choice and its small companions | 3.3.2.3 | 1 | astra-w20 | high | M |
| 3.3.2.3.4.1 | Compute choices as the image of key on T | 3.3.2.3.4 | 1 | astra-w20 | med | S |
| 3.3.2.3.4.2 | Check each listed occurrence by its own image witness | 3.3.2.3.4 | 1 | astra-w20 | low | S |
| 3.3.2.3.5 | Check lists.Enumerated for every choice | 3.3.2.3 | 3 | astra-w20 | med | S |
| 3.3.2.3.6 | Check lists.inside for each small member | 3.3.2.3 | 3 | astra-w20 | med | S |
| 3.3.2.3.7 | Restrict lists to triples when I.triple is true | 3.3.2.3 | 3 | astra-w20 | med | S |
| 3.3.2.3.8 | positive follows from q ≥ 29 | 3.3.2.3 | 5 | astra-w20 | low | S |
| 3.3.2.3.9 | Check load_eq by substituting q | 3.3.2.3 | 3 | astra-w20 | low | S |
| 3.3.2.3.10 | Check edge equals physicalEdge for every ordered pair of sites | 3.3.2.3 | 3 | astra-w20 | med | S |
| 3.3.2.3.11 | Check width equals Event.width k | 3.3.2.3 | 3 | astra-w20 | low | S |
| 3.3.2.3.12 | Inherit tests from the chosen timeline in 3.3.1.9 | 3.3.2.3 | 5 | astra-w20 | low | S |
| 3.3.2.3.13 | Supply menus by Coverage on every retained line slot | 3.3.2.3 | 3 | astra-w20 | med | M |
| 3.3.2.3.13.1 | Check Singletons for direct and other sites | 3.3.2.3.13 | 3 | astra-w20 | med | S |
| 3.3.2.3.13.2 | Check PolynomialSites.outer and GridSites on the chosen keys | 3.3.2.3.13 | 3 | astra-w20 | med | S |
| 3.3.2.3.13.3 | Check Wave.valid, cyclic book and coverage lookup | 3.3.2.3.13 | 3 | astra-w20 | med | S |
| 3.3.2.3.13.4 | Check positive weight and Words.complete | 3.3.2.3.13 | 3 | astra-w20 | med | S |
| 3.3.2.3.13.5 | Compare marker family and coefficients to the polynomial by shape | 3.3.2.3.13 | 3 | astra-w20 | med | S |
| 3.3.2.3.13.6 | Enumerate LateSites frame, bit and names from 36 onward | 3.3.2.3.13 | 3 | astra-w20 | med | S |
| 3.3.2.3.14 | For grid at 35 exclude both removed keys at age seven | 3.3.2.3 | 3 | astra-w20 | med | S |
| 3.3.2.3.15 | For late at 43 check LastBook in the outer frame with complemented direction | 3.3.2.3 | 3 | astra-w20 | med | S |
| 3.3.2.3.16 | Check unique by recovering each ordinary index from its role and site | 3.3.2.3 | 1 | astra-w20 | high | M |
| 3.3.2.3.16.1 | Exclude first by the root test and sinks by absence of a root | 3.3.2.3.16 | 1 | astra-w20 | med | S |
| 3.3.2.3.16.2 | Compare ordinary indices by finite set subtype equality | 3.3.2.3.16 | 1 | astra-w20 | med | S |
| 3.3.2.3.17 | Supply ranks via Representative for each eligible subset and choice | 3.3.2.3 | 1 | astra-w20 | high | M |
| 3.3.2.3.17.1 | Enumerate the Pick equivalence with the choice footprint | 3.3.2.3.17 | 3 | astra-w20 | med | S |
| 3.3.2.3.17.2 | Build frontRank from ordered positions and deductions | 3.3.2.3.17 | 1 | astra-w20 | high | M |
| 3.3.2.3.17.2.1 | Rank first picks by date breaking ties by enumeration index | 3.3.2.3.17.2 | 3 | astra-w20 | med | S |
| 3.3.2.3.17.2.2 | Check D on each first site equals the resulting rank value | 3.3.2.3.17.2 | 3 | astra-w20 | med | S |
| 3.3.2.3.17.2.3 | Compare all ordered rank pairs for nondecreasing role dates | 3.3.2.3.17.2 | 3 | astra-w20 | low | S |
| 3.3.2.3.17.3 | Check other deductions vanish outside the footprint on A | 3.3.2.3.17 | 3 | astra-w20 | med | S |
| 3.3.2.3.17.4 | Check zero deduction on guard sinks | 3.3.2.3.17 | 3 | astra-w20 | low | S |
| 3.3.2.3.17.5 | Check ded equals entering count plus local arrival rank | 3.3.2.3.17 | 3 | astra-w20 | med | S |
| 3.3.2.3.17.6 | Check guards have guard role | 3.3.2.3.17 | 3 | astra-w20 | low | S |
| 3.3.2.3.17.7 | Match arrivals to sorted turns through inverse numbering | 3.3.2.3.17 | 1 | astra-w20 | high | M |
| 3.3.2.3.17.7.1 | Compute turn of each inverse-numbered position | 3.3.2.3.17.7 | 1 | astra-w20 | med | S |
| 3.3.2.3.17.7.2 | Compare assigned dates with these turns including equal-date ties | 3.3.2.3.17.7 | 1 | astra-w20 | med | S |
| 3.3.2.3.17.8 | Check align by adding the prescribed shift to target site 44 | 3.3.2.3.17 | 3 | astra-w20 | med | S |
| 3.3.2.3.17.9 | Match roles at pickAge | 3.3.2.3.17 | 3 | astra-w20 | med | S |
| 3.3.2.3.17.10 | Check firstFrame at coordinate 1024+coordX | 3.3.2.3.17 | 3 | astra-w20 | med | S |
| 3.3.2.4 | Construct Rates on W with the same representative and end flag | 3.3.2 | 1 | astra-w20 | high | L |
| 3.3.2.4.1 | Choose d and verify hd by nonnegativity of the first fee | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.2 | Check pos for the actual constants and inputs | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.3 | Check live by 1024 < u × 2^date on every included site | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.4 | Check direct uses Frame.allowances at the same triple flag | 3.3.2.4 | 3 | astra-w20 | low | S |
| 3.3.2.4.5 | Verify cert for each transport table index | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.6 | Recover mask from Meeting.actual on the representative | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.7 | Supply selects for every later root on the line | 3.3.2.4 | 3 | astra-w20 | med | M |
| 3.3.2.4.7.1 | Check nd on the list of retained dates | 3.3.2.4.7 | 3 | astra-w20 | low | S |
| 3.3.2.4.7.2 | Check skip excludes first | 3.3.2.4.7 | 3 | astra-w20 | low | S |
| 3.3.2.4.7.3 | Check start equals I.j | 3.3.2.4.7 | 3 | astra-w20 | low | S |
| 3.3.2.4.7.4 | Check physical by the site role and target path | 3.3.2.4.7 | 3 | astra-w20 | med | S |
| 3.3.2.4.7.5 | Check mask zeroes donors away from their own root | 3.3.2.4.7 | 3 | astra-w20 | med | S |
| 3.3.2.4.7.6 | Check edge against connection.delta | 3.3.2.4.7 | 3 | astra-w20 | med | S |
| 3.3.2.4.7.7 | Enumerate ports injectively before date 36 | 3.3.2.4.7 | 3 | astra-w20 | med | S |
| 3.3.2.4.7.8 | Check Represents at the target for each named port | 3.3.2.4.7 | 3 | astra-w20 | med | S |
| 3.3.2.4.7.9 | Compare each donor against its vector slot | 3.3.2.4.7 | 3 | astra-w20 | med | S |
| 3.3.2.4.8 | Check deduct against q using only supported ranks | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.9 | Check fee × 2048 against Ledger.first for guard and other sites | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.10 | Supply buy via Purchase.Covered for each later root | 3.3.2.4 | 3 | astra-w20 | med | M |
| 3.3.2.4.10.1 | Check D and O singleton purchases | 3.3.2.4.10 | 3 | astra-w20 | med | S |
| 3.3.2.4.10.2 | Evaluate polynomial purchases by distinct site shape | 3.3.2.4.10 | 3 | astra-w20 | med | S |
| 3.3.2.4.10.3 | Evaluate late forest purchases on the remaining depths | 3.3.2.4.10 | 3 | astra-w20 | med | S |
| 3.3.2.4.11 | Supply heads via jointHeads for the first root | 3.3.2.4 | 1 | astra-w20 | high | M |
| 3.3.2.4.11.1 | Supply Lot by matching every choice to its footprint | 3.3.2.4.11 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.2 | Check Uniform.fixed_eq for all choices | 3.3.2.4.11 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.3 | Check Uniform.length against the selected length | 3.3.2.4.11 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.4 | Check Uniform.zero for empty gaps | 3.3.2.4.11 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.5 | Check Three.supported on the triple list | 3.3.2.4.11 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.6 | Check Three.empty for small companions | 3.3.2.4.11 | 3 | astra-w20 | low | S |
| 3.3.2.4.11.7 | Check Three.size for the footprint | 3.3.2.4.11 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.8 | Check the triple head budget and Quoted for the same prices | 3.3.2.4.11 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.9 | Build Bundle for the mixed first menu | 3.3.2.4.11 | 1 | astra-w20 | high | M |
| 3.3.2.4.11.9.1 | Check set_eq by converting each canonical list to a set | 3.3.2.4.11.9 | 3 | astra-w20 | low | S |
| 3.3.2.4.11.9.2 | Check sub for the fixed indices in J | 3.3.2.4.11.9 | 3 | astra-w20 | low | S |
| 3.3.2.4.11.9.3 | Check coords recovers the selected arc set | 3.3.2.4.11.9 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.9.4 | Check unique on the fixed indices | 3.3.2.4.11.9 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.9.5 | Test minimal by removing each arc | 3.3.2.4.11.9 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.9.6 | Check valid by containment in arcs | 3.3.2.4.11.9 | 3 | astra-w20 | low | S |
| 3.3.2.4.11.9.7 | Check showsSite in the chosen frame | 3.3.2.4.11.9 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.9.8 | Check zero when there are no gaps | 3.3.2.4.11.9 | 3 | astra-w20 | low | S |
| 3.3.2.4.11.9.9 | Check common fixed part for all companion tuples | 3.3.2.4.11.9 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.9.10 | Enumerate small by matching the complementary footprint to located markers | 3.3.2.4.11.9 | 1 | astra-w20 | high | M |
| 3.3.2.4.11.9.10.1 | Enumerate companion indices after subtracting J | 3.3.2.4.11.9.10 | 1 | astra-w20 | med | S |
| 3.3.2.4.11.9.10.2 | Check the two inverse equations of the companion equivalence | 3.3.2.4.11.9.10 | 1 | astra-w20 | med | S |
| 3.3.2.4.11.9.10.3 | Evaluate Located for each companion age and coordinate | 3.3.2.4.11.9.10 | 1 | astra-w20 | med | S |
| 3.3.2.4.11.9.11 | Check cover by recovering each pair from a selected set and tuple | 3.3.2.4.11.9 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.10 | Supply Grid for the mixed family | 3.3.2.4.11 | 3 | astra-w20 | med | M |
| 3.3.2.4.11.10.1 | Check up against the ceiling | 3.3.2.4.11.10 | 3 | astra-w20 | low | S |
| 3.3.2.4.11.10.2 | Check Scale.premium is nonnegative | 3.3.2.4.11.10 | 3 | astra-w20 | low | S |
| 3.3.2.4.11.10.3 | Check Scale.live vanishes at zero gaps | 3.3.2.4.11.10 | 3 | astra-w20 | low | S |
| 3.3.2.4.11.10.4 | Check Scale.bound against falling numerator and demand product | 3.3.2.4.11.10 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.10.5 | Check donors bound for each menu set | 3.3.2.4.11.10 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.10.6 | Check nn for every reachable rate | 3.3.2.4.11.10 | 3 | astra-w20 | low | S |
| 3.3.2.4.11.10.7 | Check pay for all picks and levels including saturation at seven | 3.3.2.4.11.10 | 3 | astra-w20 | med | S |
| 3.3.2.4.11.10.8 | Sum eraseBill across donor counts and compare cap to principal height | 3.3.2.4.11.10 | 3 | astra-w20 | med | S |
| 3.3.2.4.12 | Enumerate R and the sink equivalence with guard and arrival summands | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.13 | Check guard role for each left summand | 3.3.2.4 | 3 | astra-w20 | low | S |
| 3.3.2.4.14 | Check cost against G with the end flag of the timeline | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.15 | Check nn for G | 3.3.2.4 | 3 | astra-w20 | low | S |
| 3.3.2.4.16 | Check caps against Ledger.Arrivals for each slot and arrival index | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.17 | Check arrived dates in the named four-turn block | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.2.4.18 | Check arrived deduction equals incoming plus rank | 3.3.2.4 | 3 | astra-w20 | med | S |
| 3.3.3 | Bound charges by installed rates and pass to the chronological history sum | 3.3 | 5 | astra-w20 | med | M |
| 3.3.3.1 | Transfer representative sites through 44 and directions strictly before 44 | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.1.1 | Compare path sites on the retained prefix including the shift anchor at 44 | 3.3.3.1 | 5 | astra-w20 | med | S |
| 3.3.3.1.2 | Compare direction bits on the half-open prefix ending at 44 | 3.3.3.1 | 5 | astra-w20 | med | S |
| 3.3.3.2 | Recover chronological records from ordered helper tapes injectively | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.2.1 | Recover helper ordinals from initial labels and ordered entry lists | 3.3.3.2 | 5 | astra-w20 | med | S |
| 3.3.3.2.2 | Recover the settings and references by reading the forced singleton or empty set | 3.3.3.2 | 5 | astra-w20 | med | S |
| 3.3.3.2.3 | Compare recovered histories componentwise to cancel the encoding | 3.3.3.2 | 5 | astra-w20 | med | S |
| 3.3.3.3 | Sort the disjoint union of guards, arrivals and first positions with tie rules | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.3.1 | Compute offsets for the three disjoint position classes | 3.3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.3.2 | Check sorting by date and the prescribed order on ties | 3.3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.3.3 | Compare the inverse permutation with the named first and sink positions | 3.3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.4 | Verify adjacent visits by signed intervals including terminal tips | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.4.1 | Compare signed interval endpoints on consecutive distinct dates | 3.3.3.4 | 5 | astra-w20 | med | S |
| 3.3.3.4.2 | Check equal-date cases using the corrected Grid35 and LastBook tests | 3.3.3.4 | 5 | astra-w20 | med | S |
| 3.3.3.4.3 | Check terminal visits separately at 44 and 45 | 3.3.3.4 | 5 | astra-w20 | med | S |
| 3.3.3.5 | Install Ranked and Ground into physical_schedule | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.5.1 | Read Ground from the target, occupant and arrival cases | 3.3.3.5 | 5 | astra-w20 | med | S |
| 3.3.3.5.2 | Read Ranked from the sorted union and local offsets | 3.3.3.5 | 5 | astra-w20 | med | S |
| 3.3.3.6 | Apply guard lag 9 and 10 and exit minima to the ledger contributions | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.6.1 | Compute guard contributions at lag nine | 3.3.3.6 | 5 | astra-w20 | med | S |
| 3.3.3.6.2 | Compute guard contributions at lag ten and the older release case | 3.3.3.6 | 5 | astra-w20 | med | S |
| 3.3.3.6.3 | Take the smaller admissible exit allowance at each boundary | 3.3.3.6 | 5 | astra-w20 | med | S |
| 3.3.3.7 | Eliminate partial root matchings and the R sinks | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.7.1 | Enumerate partial donor-to-sink matches with distinct donor labels | 3.3.3.7 | 5 | astra-w20 | med | S |
| 3.3.3.7.2 | Multiply the remaining root charges after summing over the allowed targets | 3.3.3.7 | 5 | astra-w20 | med | S |
| 3.3.3.8 | Combine common_charge with charge_offer to give Paid.Charged | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.8.1 | Supply actual from rows_of_live with sub, live, refs and the trial witness | 3.3.3.8 | 5 | astra-w20 | med | S |
| 3.3.3.8.2 | Supply group by the four cohort cases of 3.3.2.1 | 3.3.3.8 | 5 | astra-w20 | med | S |
| 3.3.3.8.3 | Supply ready by evaluating Provider at this nonempty history fibre | 3.3.3.8 | 5 | astra-w20 | med | S |
| 3.3.3.9 | Apply column_of_tables with Refers, blocked and nonnegative column cost | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.9.1 | Evaluate Refers on every selected reference | 3.3.3.9 | 5 | astra-w20 | med | S |
| 3.3.3.9.2 | Project blocked from gate | 3.3.3.9 | 5 | astra-w20 | low | S |
| 3.3.3.9.3 | Multiply nonnegative frontUnit by (G/2048)^N | 3.3.3.9 | 5 | astra-w20 | low | S |
| 3.3.3.10 | Combine basic_columns, waived_columns and forced_columns into NearArc.Costs | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.10.1 | Sum the basic subcolumns over the empty setting | 3.3.3.10 | 5 | astra-w20 | med | S |
| 3.3.3.10.2 | Sum the waived subcolumns over the one free date | 3.3.3.10 | 5 | astra-w20 | med | S |
| 3.3.3.10.3 | Sum the forced subcolumns over the named joins | 3.3.3.10 | 5 | astra-w20 | med | S |
| 3.3.3.11 | Use Selected, Enumerated and Books in cost_from_books to supply PositionBounds | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.11.1 | Unfold source.charge to obtain Selected by equality | 3.3.3.11 | 5 | astra-w20 | low | S |
| 3.3.3.11.2 | Project Enumerated from the family filter | 3.3.3.11 | 5 | astra-w20 | low | S |
| 3.3.3.11.3 | Instantiate Books at flag zero with the given initial cardinality | 3.3.3.11 | 5 | astra-w20 | low | S |
| 3.3.4 | Sum histories using exact masks and average the target profiles | 3.3 | 5 | astra-w20 | med | M |
| 3.3.4.1 | Project physical histories onto central blocks preserving missing turns | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.1.1 | Compute entering and departing counts on each boundary | 3.3.4.1 | 5 | astra-w20 | med | S |
| 3.3.4.1.2 | Compare each of the four miss indicators before and after projection | 3.3.4.1 | 5 | astra-w20 | med | S |
| 3.3.4.2 | Place the compulsory arrival inside m and remove its extra factorial cost | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.2.1 | Identify the turn and ordinal occupied by the compulsory label | 3.3.4.2 | 5 | astra-w20 | med | S |
| 3.3.4.2.2 | Count permutations of the remaining m−1 additional arrivals | 3.3.4.2 | 5 | astra-w20 | med | S |
| 3.3.4.3 | Sum inclusive misses over the common target before exact inversion | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.3.1 | Sum common target weights over the miss subset constraints | 3.3.4.3 | 5 | astra-w20 | med | S |
| 3.3.4.3.2 | Invert the 16 inclusive counts by descending subset size | 3.3.4.3 | 5 | astra-w20 | med | S |
| 3.3.4.4 | Separate first-one and forced contributions over seven target bits | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.4.1 | Enumerate seven-bit profiles by first one including the all-zero case | 3.3.4.4 | 5 | astra-w20 | med | S |
| 3.3.4.4.2 | Subdivide by forced identity with its actual entry position | 3.3.4.4 | 5 | astra-w20 | med | S |
| 3.3.4.5 | Convolve a single changed block with ordinary blocks | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.5.1 | Check the ordinary vector component equals VX | 3.3.4.5 | 5 | astra-w20 | med | S |
| 3.3.4.5.2 | Check the modified vector component equals ZX+VY | 3.3.4.5 | 5 | astra-w20 | med | S |
| 3.3.4.6 | Apply terminal guard before contracting the date bands | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.6.1 | Apply the flag-dependent terminal lookup to each final state | 3.3.4.6 | 5 | astra-w20 | med | S |
| 3.3.4.6.2 | Compare the contracted coefficients by summing the intermediate state | 3.3.4.6 | 5 | astra-w20 | med | S |
| 3.3.4.7 | Identify the resulting envelope with compactTicks of install | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.7.1 | Substitute installed V and R into the original and extra endpoint tables | 3.3.4.7 | 5 | astra-w20 | med | S |
| 3.3.4.7.2 | Compare the compact and expanded sums over accepted dates termwise | 3.3.4.7 | 5 | astra-w20 | med | S |
| 3.3.5 | Supply Bounds on compactTicks including the shared 3.2.3 split for midPrice | 3.3 | 4 | astra-w20 | med | M |
| 3.3.5.1 | original compares all 51 unmodified totals to middleOriginal | 3.3.5 | 4 | astra-w20 | med | S |
| 3.3.5.1.1 | Apply triple and other guard increments (15,27),(3,63),(3,3),(0,3),(0,0) by distance | 3.3.5.1 | 4 | astra-w20 | med | S |
| 3.3.5.1.2 | Compute directed 200-bit contractions with increments on original flags | 3.3.5.1 | 4 | astra-w20 | med | S |
| 3.3.5.1.3 | Compare weighted totals without spill against the retained middle cells | 3.3.5.1 | 4 | astra-w20 | low | S |
| 3.3.5.2 | other compares each unchanged bracket at width 32 load 29 | 3.3.5 | 4 | astra-w20 | low | S |
| 3.3.5.3 | old5 checks the lower of 106434115835 millionths | 3.3.5 | 4 | astra-w20 | low | S |
| 3.3.5.4 | new4 checks the upper of 62654442015 millionths | 3.3.5 | 4 | astra-w20 | low | S |
| 3.3.5.5 | new5 checks the upper of 14320388608 millionths | 3.3.5 | 4 | astra-w20 | low | S |
| 3.3.5.6 | change_bound takes 29459 whole ticks from 1397158 to obtain 1367699 | 3.3.5 | 5 | astra-w20 | low | S |
| 3.4 | finalDate via RouteDigits.final_of_paired for 408 unrestricted date cells | 3 | 5 | astra-w20 | low | M |
| 3.4.1 | Transport deepAt to a joint finite history with a loss bound | 3.4 | 5 | astra-w20 | low | S |
| 3.4.1.1 | For 36…39 apply ordered outerDraw to the first eight labels and bound inside the average | 3.4.1 | 4 | astra-w20 | low | S |
| 3.4.1.1.1 | Check j ≥ 36 rules out the residual branch j < 34 | 3.4.1.1 | 4 | astra-w20 | low | S |
| 3.4.1.1.2 | Reindex the first eight ordered labels and fold the regional sum | 3.4.1.1 | 4 | astra-w20 | low | S |
| 3.4.1.2 | For 40…43 apply closeOuter to the whole event before regrouping the charge | 3.4.1 | 4 | astra-w20 | low | S |
| 3.4.1.2.1 | Apply guardAt at fixed target and sum before splitting at degree eleven | 3.4.1.2 | 4 | astra-w20 | low | S |
| 3.4.1.2.2 | Compare the regrouped bySize sum with the whole upper charge | 3.4.1.2 | 4 | astra-w20 | low | S |
| 3.4.1.3 | Preserve restricted joint tariff legality and identify decoded center count | 3.4.1 | 5 | astra-w20 | med | S |
| 3.4.1.3.1 | Compare restricted and original fees on a surviving pattern | 3.4.1.3 | 5 | astra-w20 | med | S |
| 3.4.1.3.2 | Check zero completion by positivity and positive completion by decoded_C | 3.4.1.3 | 5 | astra-w20 | med | S |
| 3.4.1.4 | Propagate the allowance for every coherent frame and telescope at the root | 3.4.1 | 5 | astra-w20 | med | S |
| 3.4.1.4.1 | Check frame_step on a nonnegative continuation | 3.4.1.4 | 5 | astra-w20 | med | S |
| 3.4.1.4.2 | Sum the root coefficients after applying step_bound | 3.4.1.4 | 5 | astra-w20 | med | S |
| 3.4.1.5 | Bound discarded prefix weight using 1+4p before reset | 3.4.1 | 5 | astra-w20 | med | S |
| 3.4.1.5.1 | Sum idle, direct and far moves with the nonvirgin rates | 3.4.1.5 | 4 | astra-w20 | low | S |
| 3.4.1.5.2 | Sum ordered distinct pairs using n(n−1) and weight five | 3.4.1.5 | 4 | astra-w20 | low | S |
| 3.4.1.5.3 | Sum thinnings to 2^k and check three mode totals | 3.4.1.5 | 4 | astra-w20 | low | S |
| 3.4.1.5.4 | Bound keys by 256(n+1)^2 choose(23,9) with null padding | 3.4.1.5 | 4 | astra-w20 | low | S |
| 3.4.1.5.5 | Charge each rounded edge before merging and leave the zero-loss case zero | 3.4.1.5 | 4 | astra-w20 | low | S |
| 3.4.1.6 | Bound the loss over profiles by twice the weighted error | 3.4.1 | 5 | astra-w20 | med | S |
| 3.4.1.6.1 | Enumerate the at most two compatible terminal profiles at a boundary | 3.4.1.6 | 4 | astra-w20 | low | S |
| 3.4.1.6.2 | Enumerate the at most two compatible terminal profiles away from a boundary | 3.4.1.6 | 4 | astra-w20 | low | S |
| 3.4.2 | Price history prefixes and closing moves with packed digits | 3.4 | 5 | astra-w20 | med | M |
| 3.4.2.1 | Encode the grouped rank alphabet in 315 runs | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.1.1 | Check alphabet and word count at t ≥ 32 against block eight | 3.4.2.1 | 5 | astra-w20 | med | S |
| 3.4.2.1.2 | Intersect competitor masks for each subset and use packed ranks below 16 | 3.4.2.1 | 5 | astra-w20 | med | S |
| 3.4.2.1.3 | Retain the original cost for larger masks and use rankOracleEq below date 32 | 3.4.2.1 | 5 | astra-w20 | med | S |
| 3.4.2.2 | Recover the joint census by indexed reads at the compatible profiles | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.2.1 | Compare the joint key before and after sorted mask updates | 3.4.2.2 | 5 | astra-w20 | med | S |
| 3.4.2.2.2 | Sum indexed contributions including zero for absent keys | 3.4.2.2 | 5 | astra-w20 | med | S |
| 3.4.2.3 | Compute four premium profile factors and preserve both shifted center prices | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.3.1 | Evaluate high < 4 and mid < 2 on the reachable profile grid | 3.4.2.3 | 5 | astra-w20 | low | S |
| 3.4.2.3.2 | Check digit growth by nine for four factors and by three thereafter | 3.4.2.3 | 5 | astra-w20 | low | S |
| 3.4.2.3.3 | Check 3^49 < 2^96 and the factorial rescaling at each degree | 3.4.2.3 | 5 | astra-w20 | low | S |
| 3.4.2.4 | Bound packed digit coefficients to prevent carries | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.4.1 | Compare both linear lane evaluations with the carried terminal | 3.4.2.4 | 5 | astra-w20 | med | S |
| 3.4.2.4.2 | Clear the stop-40 denominator with powers of 32400 | 3.4.2.4 | 5 | astra-w20 | med | S |
| 3.4.2.4.3 | Bound each stop-44 digit by 2^57 × 4096^i including unused positions | 3.4.2.4 | 5 | astra-w20 | low | S |
| 3.4.2.5 | Match reversed triangular indices to the original polynomial coefficients | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.5.1 | Check d=24−6c−5r recovers all fifteen positions for c+r ≤ 4 | 3.4.2.5 | 5 | astra-w20 | low | S |
| 3.4.2.5.2 | Check offsets five and six and zero continuations at total four | 3.4.2.5 | 5 | astra-w20 | low | S |
| 3.4.2.5.3 | Extract positions 24 and 18 after reduction modulo the 25th radix power | 3.4.2.5 | 5 | astra-w20 | low | S |
| 3.4.2.6 | Share checkpoints across even dates and preserve the selected cut | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.6.1 | Check coincidence through layer 24 for all eight dates | 3.4.2.6 | 5 | astra-w20 | low | S |
| 3.4.2.6.2 | Check coincidence through layer 28 for dates at least 38 | 3.4.2.6 | 5 | astra-w20 | low | S |
| 3.4.2.6.3 | For each adjacent pair stop sharing before the even date rebate | 3.4.2.6 | 5 | astra-w20 | low | S |
| 3.4.2.7 | Pool Skip, Old and Join closing moves by destination | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.7.1 | Apply the cut before reset and record pending weight for dropped states | 3.4.2.7 | 5 | astra-w20 | med | S |
| 3.4.2.7.2 | Compute Skip on all masks and Join and leave with the added bit | 3.4.2.7 | 5 | astra-w20 | med | S |
| 3.4.2.7.3 | Compute Old by Marks.update retaining the k > 3 exception | 3.4.2.7 | 5 | astra-w20 | med | S |
| 3.4.2.8 | Fuse the last two phases without an intermediate cut | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.8.1 | Restrict fusion to phase two strictly before the final date | 3.4.2.8 | 5 | astra-w20 | med | S |
| 3.4.2.8.2 | Send all emitted edges directly to the closing pool with zero intermediate discard | 3.4.2.8 | 5 | astra-w20 | med | S |
| 3.4.2.9 | Sum penultimate marked splits with binomial multiplicity before componentwise ceilings | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.9.1 | Check multiplicity choose(k−a,i−h) on h ≤ i ≤ h+k−a and zero elsewhere | 3.4.2.9 | 5 | astra-w20 | low | S |
| 3.4.2.9.2 | Group next prices by i, check bit and destination center | 3.4.2.9 | 5 | astra-w20 | med | S |
| 3.4.2.9.3 | Round each of the three pooled components separately after applying the move coefficient | 3.4.2.9 | 5 | astra-w20 | med | S |
| 3.4.2.10 | Use result_eq for paired_eq and apply earlyTicks_bound through late_exact | 3.4.2 | 5 | astra-w20 | low | S |
| 3.4.2.10.1 | Convert k,u,t to live indices and prove 0 < u+29 ≤ 45 and 36 ≤ t+36 < 44 | 3.4.2.10 | 5 | astra-w20 | low | S |
| 3.4.2.10.2 | Substitute result_eq at those indices and cast the integer ceiling comparison | 3.4.2.10 | 5 | astra-w20 | low | S |
| 3.4.3 | Supply L.valid via Packed.valid_bare | 3.4 | 5 | astra-w20 | low | S |
| 3.4.3.1 | Use same4 at depth nine to show nonnegative evaluate | 3.4.3 | 5 | astra-w20 | low | S |
| 3.4.3.1.1 | Alias29PinAllAccess.same4 at b=9 identifies evaluate with a natural cast | 3.4.3.1 | 6 | astra-w20 | low | S |
| 3.4.3.2 | Check both integer-to-natural identities in bare.valid | 3.4.3 | 5 | astra-w20 | low | S |
| 3.4.4 | Supply checks with one common cut per row for all eight pairedTicks caps | 3.4 | 3 | astra-w20 | med | M |
| 3.4.4.1 | Select one cut for each of the 51 width and load pairs | 3.4.4 | 3 | astra-w20 | med | S |
| 3.4.4.2 | Compute moments with shortRate, shortTop, W and the loss term | 3.4.4 | 3 | astra-w20 | med | S |
| 3.4.4.3 | Sum nine group ceilings separately for each date | 3.4.4 | 3 | astra-w20 | med | S |
| 3.4.4.4 | Compare all 204 cells at dates 36…39 with dateCap | 3.4.4 | 3 | astra-w20 | med | S |
| 3.4.4.5 | Compare all 204 cells at dates 40…43 with dateCap | 3.4.4 | 3 | astra-w20 | med | S |
| 3.4.4.6 | Sum installed caps to 114961936 with zero spare | 3.4.4 | 4 | astra-w20 | low | S |
| 3.5 | Assemble the four estimates with heavy_of_retained | 3 | 6 | astra-w20 | low | S |
| 3.5.1 | sweep_unrestricted restores regular using the sweep charge and W_nonneg | 3.5 | 6 | astra-w20 | low | S |
| 3.5.2 | early_unrestricted restores the first sum using spillS and W_nonneg | 3.5 | 6 | astra-w20 | low | S |
| 3.5.3 | unrestricted restores middle mass using physical_counts and W_nonneg | 3.5 | 6 | astra-w20 | low | S |
| 3.5.4 | physical_direct uses the middle residual and last_direct for finalDate | 3.5 | 6 | astra-w20 | low | S |
| 3.5.5 | arithmetic_direct bounds all price totals | 3.5 | 6 | astra-w20 | low | S |
| 3.5.5.1 | sweepCaps width 16 gives 1199707 | 3.5.5 | 6 | astra-w20 | low | S |
| 3.5.5.2 | sweepCaps width 32 gives 4037459 | 3.5.5 | 6 | astra-w20 | low | S |
| 3.5.5.3 | sweepCaps width 64 gives 47150 | 3.5.5 | 6 | astra-w20 | low | S |
| 3.5.5.4 | firstPrice_sum gives 388974387 | 3.5.5 | 6 | astra-w20 | low | S |
| 3.5.5.5 | midPrice_sum gives 9256927 | 3.5.5 | 6 | astra-w20 | low | S |
| 3.5.5.6 | spillTotal separately pays 21242 | 3.5.5 | 6 | astra-w20 | low | S |
| 3.5.5.7 | dateBounds and finalCap give 114961936 | 3.5.5 | 6 | astra-w20 | low | S |
| 3.5.6 | LargePort.heavy combines Physical and Arithmetic for the scaled bill | 3.5 | 6 | astra-w20 | low | S |
| 3.6 | Fit the heavy proof into the global resource gates | 3 | 0 | astra-w20 | high | M |
| 3.6.1 | Account for the heavy contribution to the 32 MiB closure | 3.6 | 0 | astra-w20 | high | S |
| 3.6.1.1 | Measure the additional bytes in the transitive source closure of the heavy supplier | 3.6.1 | 0 | astra-w20 | high | S |
| 3.6.1.1.1 | Count the 592 new Heavy*2752.lean files at aa5d12e5a against 9b5586cc3 as 1539521 source bytes | 3.6.1.1 | 2 | astra-w20 | low | S |
| 3.6.1.1.2 | Measure reachable files and additional dependencies at the eventual assembled revision | 3.6.1.1 | 0 | astra-w20 | high | S |
| 3.6.1.2 | Deduplicate against the rest of the root and compare the complete closure to 32 MiB | 3.6.1 | 0 | astra-w20 | high | S |
| 3.6.2 | Account for the heavy contribution to the 10 h check | 3.6 | 0 | astra-w20 | high | M |
| 3.6.2.1 | Measure queued validation time for sweep certificates | 3.6.2 | 0 | astra-w20 | high | S |
| 3.6.2.2 | Measure queued validation time for first and middle certificates counting shared modules once | 3.6.2 | 0 | astra-w20 | high | S |
| 3.6.2.3 | Measure queued validation time for the 408 packed final cells | 3.6.2 | 0 | astra-w20 | high | S |
| 3.6.2.4 | Compare complete root elapsed time on the prescribed host with 10 h | 3.6.2 | 0 | astra-w20 | high | S |
| 3.6.3 | Check the 24 GiB per-module ceiling for the heavy dependencies | 3.6 | 0 | astra-w20 | high | S |
| 3.6.3.1 | Measure maximum module memory for retained histories and certificates | 3.6.3 | 0 | astra-w20 | high | S |
| 3.6.3.2 | Measure maximum module memory for packed lanes and final certificates | 3.6.3 | 0 | astra-w20 | high | S |
| 3.6.3.3 | Check each heavy module peak against 24 GiB | 3.6.3 | 0 | astra-w20 | high | S |

## 4. Measure and lookup

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 4 | Realize one joint measure for the grid and the physical lookup | 1.1 | 1 | astra-w21 | high | L |
| 4.1 | CM — completed marginal | 4 | 1 | astra-w21 | med | M |
| 4.1.1 | Specify the joint table fibres | 4.1 | 0 | astra-w21 | med | M |
| 4.1.2 | Derive the marginal from fibre counts | 4.1 | 0 | astra-w21 | med | M |
| 4.2 | PM — installed marginal | 4 | 1 | astra-w21 | med | M |
| 4.2.1 | Identify the physical installation | 4.2 | 0 | astra-w21 | med | M |
| 4.2.2 | Check the fixed point at the completed grid | 4.2 | 0 | astra-w21 | med | M |
| 4.3 | FF — preserve the failure fibres | 4 | 1 | astra-w21 | med | M |
| 4.3.1 | Identify the failure partition | 4.3 | 0 | astra-w21 | med | M |
| 4.3.2 | Sum on each fibre | 4.3 | 0 | astra-w21 | med | M |
| 4.4 | R4 and R10 — supply the measure inputs | 4 | 1 | astra-w21 | med | M |
| 4.4.1 | Represent the tag mass | 4.4 | 0 | astra-w21 | med | M |
| 4.4.2 | Use a partial probe for menu averaging | 4.4 | 0 | astra-w21 | med | M |
| 4.4.3 | Bind the actual lookup to the same exterior | 4.4 | 0 | astra-w21 | med | M |

## 5. Nonce, injection and verifier release

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 5 | Instantiate the nonce, service and verifier inputs of installedPath2752_place_pop for the switched programs | 1.1 | 1 | astra-w22 | high | L |
| 5.1 | Construct one finite installed population carrying the reader charges | 5 | 1 | astra-w22 | high | L |
| 5.1.1 | ReaderGridPPop2752.installedPath2752_place_pop combines the supplied hypotheses | 5.1 | 6 | astra-w22 | low | S |
| 5.1.2 | readerPopulation supplies readout, hI_pop and hKb | 5.1 | 5 | astra-w22 | low | S |
| 5.1.2.1 | PopulationScope.domain includes bank sites, trial sites and the message pair image | 5.1.2 | 5 | astra-w22 | low | S |
| 5.1.2.2 | Sampling.scope restricts the projection to that domain | 5.1.2 | 5 | astra-w22 | low | S |
| 5.1.2.3 | T.Represents keys for the concrete installed basis | 5.1.2 | 1 | astra-w22 | med | M |
| 5.1.2.3.1 | Identify every installed coordinate with its indexed table entry | 5.1.2.3 | 0 | astra-w22 | med | M |
| 5.1.2.3.2 | Supply finite Z and R, nonempty R and decidable equality on J | 5.1.2.3 | 0 | astra-w22 | low | S |
| 5.1.2.4 | PoolReadout.index retains two key halves, raw and coin tickets, extras and remaining coordinates | 5.1.2 | 5 | astra-w22 | low | S |
| 5.1.2.5 | Sampling.fillFallback completes fibres assuming Room | 5.1.2 | 5 | astra-w22 | low | S |
| 5.1.2.5.1 | roomOfColumn specializes ColumnLaw.room for the chosen rows under 5.1.2.6 | 5.1.2.5 | 5 | astra-w22 | low | S |
| 5.1.2.5.1.1 | ColumnLaw.prescribed embeds usable cylinders into the full sample fibre | 5.1.2.5.1 | 5 | astra-w22 | low | S |
| 5.1.2.5.1.2 | fillFallback partitions leftover capacity separately for each key pair | 5.1.2.5.1 | 5 | astra-w22 | low | S |
| 5.1.2.5.2 | Template.poolIndex retains the population equivalence | 5.1.2.5 | 5 | astra-w22 | low | S |
| 5.1.2.5.3 | Draw.free on the declared fibres gives the free coordinates | 5.1.2.5 | 5 | astra-w22 | low | S |
| 5.1.2.6 | Specialize 4.6 to the exact selectedRows mask before invoking roomOfColumn | 5.1.2 | 1 | astra-w22 | high | M |
| 5.1.2.6.1 | Identify the coin and table fibres in 4.6.1 with those for selectedRows | 5.1.2.6 | 0 | astra-w22 | high | M |
| 5.1.2.6.2 | Check live_eq from 4.6.2 on the enlarged recorded and fixed sets | 5.1.2.6 | 0 | astra-w22 | high | M |
| 5.1.2.7 | SignedRow.poolRows supplies rows and BaseRules under the bank bound | 5.1.2 | 5 | astra-w22 | low | S |
| 5.1.2.7.1 | installedRaw recovers Gen from lastKeeps and Ordinary.installed_raw | 5.1.2.7 | 5 | astra-w22 | low | S |
| 5.1.2.7.2 | memberRaw transports the same raw table into each member | 5.1.2.7 | 5 | astra-w22 | low | S |
| 5.1.2.7.3 | Instantiate BaseRules and SignedRow for each member | 5.1.2.7 | 1 | astra-w22 | med | M |
| 5.1.2.7.3.1 | Fix profile with the shared menu law | 5.1.2.7.3 | 0 | astra-w22 | med | M |
| 5.1.2.7.3.2 | Identify cap with the retained prefix | 5.1.2.7.3 | 0 | astra-w22 | med | M |
| 5.1.2.7.3.3 | Identify release with the grant chronology in 5.8 | 5.1.2.7.3 | 0 | astra-w22 | med | M |
| 5.1.2.7.3.4 | Check hb on the chosen basis | 5.1.2.7.3 | 0 | astra-w22 | low | S |
| 5.1.2.8 | poolFields produces GrantData from TraceReady | 5.1.2 | 5 | astra-w22 | low | S |
| 5.1.2.8.1 | Supply Certified on active ordinaryVector ranks via 2.1 | 5.1.2.8 | 1 | astra-w19 | med | L |
| 5.1.2.8.1.1 | Transport the active trace to the member used by poolFields | 5.1.2.8.1 | 0 | astra-w19 | med | M |
| 5.1.2.9 | poolPopulation specializes grantPopulation to the readout | 5.1.2 | 5 | astra-w22 | low | S |
| 5.1.2.9.1 | completePopulation supplies rep, room, traceOK and messages to the count | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.2 | scannedPopulation supplies top at every member via scanOfMembers | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.3 | selectedPopulation supplies PriorEvidence via returnPrior | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.4 | PoolReadout.split, identity, shuffle and seed give the PM coordinates | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.5 | PoolReadout.cover proves coverage for each site | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.6 | destinationAt identifies the transported lastTableAt | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.7 | secretAt gives keyAt for the two halves | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.8 | commonCoins proves coins agree for two rows of equal base | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.9 | GrantData.fields matches the raw, release, profile and cap projections | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.10 | GrantData.trace is exactly TraceReady at ordinaryVector | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.9.11 | unusableMass supplies the size input at lostMass | 5.1.2.9 | 5 | astra-w22 | low | S |
| 5.1.2.10 | ReaderInputs converts aggregate I to hI_pop with auxiliary Kc | 5.1.2 | 5 | astra-w22 | low | S |
| 5.1.2.11 | ReaderAllowance proves hKb per row by expanding auxiliary Kc | 5.1.2 | 5 | astra-w22 | low | S |
| 5.1.2.11.1 | Compute 26 × 119808 = 3115008 for the unusable allowance | 5.1.2.11 | 2 | astra-w22 | low | S |
| 5.1.2.11.2 | Identify star and M in the count with the installed per-row charges | 5.1.2.11 | 0 | astra-w22 | med | M |
| 5.1.3 | unusableMass derives hε via Sampling.carrier_count | 5.1 | 5 | astra-w22 | low | S |
| 5.1.3.1 | Match Us and ε to the common population and outer reserve | 5.1.3 | 0 | astra-w22 | med | M |
| 5.1.4 | Share Δω, dω, tω, xω and G across charge suppliers and both exchanges | 5.1 | 1 | astra-w22 | med | M |
| 5.1.4.1 | Prove hΔ for each usable row | 5.1.4 | 0 | astra-w22 | med | S |
| 5.1.4.2 | Prove hk for each pair of key halves | 5.1.4 | 0 | astra-w22 | med | S |
| 5.1.4.3 | Match hD0 and eD to the Q charge supplier | 5.1.4 | 0 | astra-w22 | med | M |
| 5.1.4.4 | Match hM and eM to the middle supplier | 5.1.4 | 0 | astra-w22 | med | M |
| 5.1.4.5 | Match hA and eA to the upper supplier | 5.1.4 | 0 | astra-w22 | med | M |
| 5.1.4.6 | Match hJ to the stopped state count | 5.1.4 | 0 | astra-w22 | med | M |
| 5.1.4.7 | Derive d0 for D0 | 5.1.4 | 0 | astra-w22 | low | S |
| 5.1.4.8 | Derive m0 for M | 5.1.4 | 0 | astra-w22 | low | S |
| 5.1.4.9 | Derive a0 for A | 5.1.4 | 0 | astra-w22 | low | S |
| 5.1.4.10 | Derive z0 for Z | 5.1.4 | 0 | astra-w22 | low | S |
| 5.1.4.11 | Derive j0 for Jx | 5.1.4 | 0 | astra-w22 | low | S |
| 5.1.4.12 | Transport budget to the same T and star | 5.1.4 | 0 | astra-w22 | med | M |
| 5.2 | Install the capped launch on every usable trial | 5 | 1 | astra-w22 | med | L |
| 5.2.1 | ReaderWriterLaunch2752.Trial provides x1, hX, fits and hIL | 5.2 | 5 | astra-w22 | low | S |
| 5.2.1.1 | x1 follows from the win indicator | 5.2.1 | 5 | astra-w22 | low | S |
| 5.2.1.2 | hX retains successful execution off failure | 5.2.1 | 5 | astra-w22 | low | S |
| 5.2.1.3 | fits bounds every sign before the terminal call | 5.2.1 | 5 | astra-w22 | low | S |
| 5.2.1.4 | hIL places the first inactive launch in I | 5.2.1 | 5 | astra-w22 | low | S |
| 5.2.1.5 | Instantiate Trial with SignerLog.sub and the switched pg | 5.2.1 | 0 | astra-w22 | med | M |
| 5.2.1.6 | Match the Q−2 raw cap to N = Q−6 and compiled padding | 5.2.1 | 0 | astra-w22 | med | M |
| 5.2.2 | ReaderInstalledCompiled.scanAt makes the top scan total | 5.2 | 5 | astra-w22 | med | S |
| 5.2.2.1 | Keygen.Local.run preserves the key on fallback | 5.2.2 | 5 | astra-w22 | low | S |
| 5.2.2.2 | activeTop excludes the default pair by from_result and absence of outerMiss | 5.2.2 | 5 | astra-w22 | low | S |
| 5.2.2.3 | TopReplay.optional enumerates the leaf schedule and coefficients | 5.2.2 | 5 | astra-w22 | low | S |
| 5.2.2.4 | scanOptional and scanOfMembers classify upper reads without prior success | 5.2.2 | 5 | astra-w22 | low | S |
| 5.2.3 | Establish lastWriter for every Active sign with an agreeing prefix | 5.2 | 1 | astra-w22 | high | L |
| 5.2.3.1 | Identify the actual retained successful call and Clear and First witnesses | 5.2.3 | 0 | astra-w22 | med | M |
| 5.2.3.2 | Recover its entire returned record using 5.6 and 5.7 | 5.2.3 | 0 | astra-w22 | high | L |
| 5.2.3.3 | Rewrite response and writes to exclude Diff | 5.2.3 | 0 | astra-w22 | med | M |
| 5.3 | Place launch markers on the PM projection given 5.1.2 and 5.6 | 5 | 5 | astra-w22 | med | S |
| 5.3.1 | Count.Grid.physical transfers count bounds to places | 5.3 | 5 | astra-w22 | low | S |
| 5.3.2 | Supply RunGrid fields from the installed exchange | 5.3 | 5 | astra-w22 | low | S |
| 5.3.2.1 | Identify hash on the completed table | 5.3.2 | 5 | astra-w22 | low | S |
| 5.3.2.2 | Identify common retained data on every fibre | 5.3.2 | 5 | astra-w22 | low | S |
| 5.3.2.2.1 | Compare sk in two completions of one retained projection | 5.3.2.2 | 5 | astra-w22 | low | S |
| 5.3.2.2.2 | Compare tree in the two completions via common coins | 5.3.2.2 | 5 | astra-w22 | low | S |
| 5.3.2.2.3 | Compare N in the two completions | 5.3.2.2 | 5 | astra-w22 | low | S |
| 5.3.2.3 | Identify pay with the actual ordered payments | 5.3.2 | 5 | astra-w22 | low | S |
| 5.3.2.3.1 | Compute point2752.h = 197 | 5.3.2.3 | 2 | astra-w22 | low | S |
| 5.3.2.3.2 | Compute point2752.T = 75723 | 5.3.2.3 | 2 | astra-w22 | low | S |
| 5.3.2.3.3 | installedPay turns Clear into PaySupport at the chosen sign | 5.3.2.3 | 5 | astra-w22 | low | S |
| 5.3.2.4 | Identify gate predicates on all genuine packets | 5.3.2 | 5 | astra-w22 | low | S |
| 5.3.2.4.1 | sourceRow uses Traced and off to exclude an unusable witness | 5.3.2.4 | 5 | astra-w22 | low | S |
| 5.3.2.4.2 | Supply QuarterGate.service at the witness tape | 5.3.2.4 | 5 | astra-w22 | low | S |
| 5.3.2.4.3 | Supply event by unfolding InputEvent and OtherEvent | 5.3.2.4 | 5 | astra-w22 | low | S |
| 5.3.2.4.4 | Identify Q.isQ with isQuarter for shape | 5.3.2.4 | 5 | astra-w22 | low | S |
| 5.3.2.4.5 | Supply apart from FamDisj | 5.3.2.4 | 5 | astra-w22 | low | S |
| 5.3.2.4.6 | Choose L and prove layout on every genuine ring | 5.3.2.4 | 5 | astra-w22 | low | S |
| 5.3.2.4.7 | Match pair.zeros to siteZeros | 5.3.2.4 | 5 | astra-w22 | low | S |
| 5.3.2.4.8 | Exclude releasedAt through the stop for hidden | 5.3.2.4 | 5 | astra-w22 | low | S |
| 5.3.2.5 | Supply OnDraw on usable rows and choose loc on queries | 5.3.2 | 5 | astra-w22 | low | S |
| 5.3.2.5.1 | Identify OnDraw.size with Q−6 | 5.3.2.5 | 5 | astra-w22 | low | S |
| 5.3.2.5.2 | Identify seed with key i j | 5.3.2.5 | 5 | astra-w22 | low | S |
| 5.3.2.5.3 | Identify hash with the extension of lastTable | 5.3.2.5 | 5 | astra-w22 | low | S |
| 5.3.2.5.4 | Identify service with the installed grid service | 5.3.2.5 | 5 | astra-w22 | low | S |
| 5.3.2.5.5 | Identify tree with the member tree | 5.3.2.5 | 5 | astra-w22 | low | S |
| 5.3.2.5.6 | Identify labels with the member labels | 5.3.2.5 | 5 | astra-w22 | low | S |
| 5.3.2.5.7 | Identify event with gridIEP | 5.3.2.5 | 5 | astra-w22 | low | S |
| 5.3.2.5.8 | Prove domain by covering rawScope | 5.3.2.5 | 5 | astra-w22 | low | S |
| 5.3.2.6 | Build facts from physical prefix and grant witnesses | 5.3.2 | 5 | astra-w22 | low | S |
| 5.3.2.6.1 | replayRow.point identifies the old and new point | 5.3.2.6 | 5 | astra-w22 | low | S |
| 5.3.2.6.2 | Recorded.active characterizes kept at a different place | 5.3.2.6 | 5 | astra-w22 | low | S |
| 5.3.2.6.3 | Recorded.fromRow compares the installed gate with the snapshot | 5.3.2.6 | 5 | astra-w22 | low | S |
| 5.3.2.6.4 | Recorded.toRow compares the snapshot with the installed gate | 5.3.2.6 | 5 | astra-w22 | low | S |
| 5.3.2.6.5 | localFacts.retain transports kept across two snapshots via readTest | 5.3.2.6 | 5 | astra-w22 | low | S |
| 5.3.2.6.6 | localFacts.write restricts the usable writer to times below stop | 5.3.2.6 | 5 | astra-w22 | low | S |
| 5.3.2.6.7 | localFacts.obs selects a readTest on the recovered view | 5.3.2.6 | 5 | astra-w22 | low | S |
| 5.3.2.6.8 | localFacts.source turns a seen source test into an old input | 5.3.2.6 | 5 | astra-w22 | low | S |
| 5.3.2.6.9 | localFacts.target recovers the test on the target away from the decoded middle | 5.3.2.6 | 5 | astra-w22 | low | S |
| 5.3.3 | Split the unconditional destination population as retained base × Vp at each p | 5.3 | 5 | astra-w22 | low | S |
| 5.3.3.1 | Construct destEquiv including unusable trials | 5.3.3 | 5 | astra-w22 | low | S |
| 5.3.3.2 | Prove splitP by erasing exactly the genuine quarter packets | 5.3.3 | 5 | astra-w22 | low | S |
| 5.3.3.3 | Transport the PM marginal without conditioning on usability | 5.3.3 | 5 | astra-w22 | low | S |
| 5.3.4 | Cover I by bad or a marked clearIssue with a repeat | 5.3 | 5 | astra-w22 | low | S |
| 5.3.4.1 | Select the first offending launch and its place | 5.3.4 | 5 | astra-w22 | low | S |
| 5.3.4.2 | Expose the retained projection witness for the marker | 5.3.4 | 5 | astra-w22 | low | S |
| 5.3.4.3 | Show the observed repeat evaluates on the actual Vp | 5.3.4 | 5 | astra-w22 | low | S |
| 5.4 | Bound nonce repeats on each marked fibre and price the global exception | 5 | 5 | astra-w22 | med | S |
| 5.4.1 | catalogRare gives exceptional fraction at most 2^(-1500) | 5.4 | 5 | astra-w22 | low | S |
| 5.4.1.1 | Comparison.price splits heavy, crowded and clipped failures | 5.4.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.1 | Bound heavy preimages by backward row exposure | 5.4.1.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.1.1 | Erase the current row while retaining the prior target set | 5.4.1.1.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.1.1.1 | Check disjoint row addresses in each ordered path | 5.4.1.1.1.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.1.2 | Iterate the exponential moment for the inverse image size | 5.4.1.1.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.1.2.1 | Compute the one-step coefficient bound 1 + 2^(-56) | 5.4.1.1.1.2 | 2 | astra-w22 | low | S |
| 5.4.1.1.1.2.2 | preimageTail bounds the last exponent for k ≤ 15 | 5.4.1.1.1.2 | 5 | astra-w22 | low | S |
| 5.4.1.1.2 | Bound bucket occupancy above 2048 | 5.4.1.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.2.1 | Specialize the row moment to a singleton output | 5.4.1.1.2 | 5 | astra-w22 | low | S |
| 5.4.1.1.2.2 | Compute the occupancy threshold from the atom bound | 5.4.1.1.2 | 2 | astra-w22 | low | S |
| 5.4.1.1.3 | clippedTail bounds the fluctuation of the clipped shared-row comparison | 5.4.1.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.3.1 | Off-diagonal mean is at most 63 fee / 64 | 5.4.1.1.3 | 5 | astra-w22 | low | S |
| 5.4.1.1.3.1.1 | pairPrice uses the two-coordinate estimate for distinct inputs | 5.4.1.1.3.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.3.1.2 | Diagonal term is zero by definition | 5.4.1.1.3.1 | 2 | astra-w22 | low | S |
| 5.4.1.1.3.2 | Clip both bucket masses before diagonal subtraction | 5.4.1.1.3 | 5 | astra-w22 | low | S |
| 5.4.1.1.3.2.1 | Compute cap as 2048 × 2^20 × fee | 5.4.1.1.3.2 | 2 | astra-w22 | low | S |
| 5.4.1.1.3.2.2 | Show clipping is inactive for light vectors on uncrowded rows | 5.4.1.1.3.2 | 5 | astra-w22 | low | S |
| 5.4.1.1.3.3 | Bound the change after exposing one coordinate and sum the squares | 5.4.1.1.3 | 5 | astra-w22 | low | S |
| 5.4.1.1.3.3.1 | Compare the two affected output buckets | 5.4.1.1.3.3 | 5 | astra-w22 | low | S |
| 5.4.1.1.3.3.2 | Apply the prefix moment to the conditional differences | 5.4.1.1.3.3 | 5 | astra-w22 | low | S |
| 5.4.1.1.4 | Construct the actual Comparison for the selected array | 5.4.1.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.4.1 | Prove size for n at most twice the alphabet cardinal | 5.4.1.1.4 | 5 | astra-w22 | low | S |
| 5.4.1.1.4.2 | Prove depth for both paths of length at most 15 | 5.4.1.1.4 | 5 | astra-w22 | low | S |
| 5.4.1.1.4.3 | Prove Backward.flat for each projection and read | 5.4.1.1.4 | 5 | astra-w22 | low | S |
| 5.4.1.1.4.4 | Prove Backward.apart for each earlier read | 5.4.1.1.4 | 5 | astra-w22 | low | S |
| 5.4.1.1.4.5 | Give injective entry maps from both alphabets into the comparison row | 5.4.1.1.4 | 5 | astra-w22 | low | S |
| 5.4.1.1.4.6 | Show flat for the final row over the remaining coordinates | 5.4.1.1.4 | 5 | astra-w22 | low | S |
| 5.4.1.1.4.7 | Prove earlier by comparing two completions of the final projection | 5.4.1.1.4 | 5 | astra-w22 | low | S |
| 5.4.1.2 | Compute 512 × 992 × 512 × 412 ≤ 2^37 and total catalog size ≤ 2^320 | 5.4.1 | 2 | astra-w22 | low | S |
| 5.4.2 | allComparisons bounds each ordered first test off the catalog exception | 5.4 | 5 | astra-w22 | low | S |
| 5.4.2.1 | Descend a repeated half or quarter to distinct earlier inputs | 5.4.2 | 5 | astra-w22 | low | S |
| 5.4.2.1.1 | Specialize Width.prior and earliest to this owner | 5.4.2.1 | 5 | astra-w22 | low | S |
| 5.4.2.2 | Quarter position zero costs at most one atom | 5.4.2 | 5 | astra-w22 | low | S |
| 5.4.2.2.1 | Replace the two distinct entries and sum over the projected answer | 5.4.2.2 | 5 | astra-w22 | low | S |
| 5.4.2.3 | Later steps use the comparison indexed by the two opposite labels | 5.4.2 | 5 | astra-w22 | low | S |
| 5.4.2.3.1 | Fix both opposite labels before replacing the two entries | 5.4.2.3 | 5 | astra-w22 | low | S |
| 5.4.2.3.2 | Apply pairSum in the fixed tuple and then freshness | 5.4.2.3 | 5 | astra-w22 | low | S |
| 5.4.2.4 | Sum the ordered sector budgets to at most 119808 tests | 5.4.2 | 2 | astra-w22 | low | S |
| 5.4.3 | Grid.countAt and countedPopulation lift the pointwise comparison | 5.4 | 5 | astra-w22 | med | S |
| 5.4.3.1 | UpperWalk.recover and fromColumns reconstruct the pre-exchange menu | 5.4.3 | 5 | astra-w22 | low | S |
| 5.4.3.1.1 | MenuSource.build installs the cache and UndoWalk.undoPlaced | 5.4.3.1 | 5 | astra-w22 | low | S |
| 5.4.3.1.2 | Connect the normalized snapshot to the actual cache from 2.2 | 5.4.3.1 | 0 | astra-w22 | med | M |
| 5.4.3.2 | measuredPopulation retains all charged markers | 5.4.3 | 5 | astra-w22 | low | S |
| 5.4.3.3 | grantPopulation uses equality at examined active ranks | 5.4.3 | 5 | astra-w22 | med | S |
| 5.4.3.3.1 | VectorView.extract gives ordered labels on realizable snapshots | 5.4.3.3 | 5 | astra-w22 | low | S |
| 5.4.3.3.2 | InactiveVector reads the untouched leaf vector | 5.4.3.3 | 5 | astra-w22 | low | S |
| 5.4.3.3.3 | Snapshot.realOperands recovers operands from Realized and DeepAllowed | 5.4.3.3 | 5 | astra-w22 | low | S |
| 5.4.3.3.3.1 | SeedPort ties Frame to actual selected signer rows | 5.4.3.3.3 | 5 | astra-w22 | low | S |
| 5.4.3.3.3.2 | StoredOperands and QuarterLoads identify the physical loads | 5.4.3.3.3 | 5 | astra-w22 | low | S |
| 5.4.3.3.3.3 | DeepAddress, DeepReply and DeepClose validate the row recursion | 5.4.3.3.3 | 5 | astra-w22 | low | S |
| 5.4.3.3.3.4 | SupplierBlocks supplies actualZeros and machineOfCache | 5.4.3.3.3 | 5 | astra-w22 | low | S |
| 5.4.3.3.3.5 | Instantiate Realized on the successful snapshots from 2.3 | 5.4.3.3.3 | 0 | astra-w22 | med | M |
| 5.4.3.3.4 | ranksOfBlocks derives rank evidence from Block.rankEvidence | 5.4.3.3 | 5 | astra-w22 | low | S |
| 5.4.3.3.4.1 | atPlaceOffer ties the offered value to reachable paid x | 5.4.3.3.4 | 5 | astra-w22 | low | S |
| 5.4.3.3.4.2 | atRankValue recovers all eight Fill outputs at the rank | 5.4.3.3.4 | 5 | astra-w22 | low | S |
| 5.4.3.3.4.3 | MachineAddress.address decodes the eight little-endian words | 5.4.3.3.4 | 5 | astra-w22 | low | S |
| 5.4.3.3.5 | Supply ReplayLive, LiveVisits and Examined without imposing equality off path | 5.4.3.3 | 0 | astra-w22 | med | M |
| 5.4.3.3.6 | grantTrace.hidden compares grantHide across two owners via memberHide | 5.4.3.3 | 5 | astra-w22 | low | S |
| 5.5 | Inject marked places and bound service charges under the installed grid hypotheses | 5 | 5 | astra-w22 | med | S |
| 5.5.1 | distinct gives an injection into Fin (2^40) × Fin 15 assuming RealFacts | 5.5 | 5 | astra-w22 | low | S |
| 5.5.1.1 | trace identifies deleted reads before payment as external queries | 5.5.1 | 5 | astra-w22 | low | S |
| 5.5.1.2 | gateCoverage uses the first unreleased deleted query to force a Q input | 5.5.1 | 5 | astra-w22 | low | S |
| 5.5.1.2.1 | QuarterGate.first constructs Physical.FirstAsk when no earlier deletion occurred | 5.5.1.2 | 5 | astra-w22 | low | S |
| 5.5.1.3 | grantLocality excludes earlier release before this launch | 5.5.1 | 5 | astra-w22 | low | S |
| 5.5.1.4 | clear excludes inputs before the chosen stop | 5.5.1 | 5 | astra-w22 | low | S |
| 5.5.1.5 | init equates the witness and common real initial states | 5.5.1 | 5 | astra-w22 | low | S |
| 5.5.1.6 | step transports equal states across undeleted reads | 5.5.1 | 5 | astra-w22 | low | S |
| 5.5.1.7 | publicLaunch.payment recovers the same place at the witness ordinal | 5.5.1 | 5 | astra-w22 | low | S |
| 5.5.1.7.1 | Compare the two completions through skips and earlier failed visits | 5.5.1.7 | 5 | astra-w22 | low | S |
| 5.5.1.7.2 | Preserve the first payment index even if success at that place differs | 5.5.1.7 | 5 | astra-w22 | low | S |
| 5.5.1.7.3 | Derive the 15 bound only for the capped subrun | 5.5.1.7 | 5 | astra-w22 | low | S |
| 5.5.1.7.4 | signRoom bounds call index by the residual issue budget of 2^40 | 5.5.1.7 | 5 | astra-w22 | low | S |
| 5.5.2 | paidInputs and ServiceInputs.service instantiate ServiceFacts at each chosen sign | 5.5 | 5 | astra-w22 | low | S |
| 5.5.2.1 | init gives agreement at zero | 5.5.2 | 5 | astra-w22 | low | S |
| 5.5.2.2 | localRecordRecovery decodes a deleted fresh input at the same place | 5.5.2 | 5 | astra-w22 | low | S |
| 5.5.2.2.1 | ServiceInputs.clear excludes before via oldEvent and the no-generation guard | 5.5.2.2 | 5 | astra-w22 | low | S |
| 5.5.2.2.2 | ServiceInputs.classify gives a middle hit or the after test via observe | 5.5.2.2 | 5 | astra-w22 | low | S |
| 5.5.2.2.3 | Compare before and after with the observation on the erased snapshot | 5.5.2.2 | 5 | astra-w22 | low | S |
| 5.5.2.3 | writer transports an earlier sign using lastWriter | 5.5.2 | 5 | astra-w22 | low | S |
| 5.5.2.3.1 | PriorData.room places stop before the horizon | 5.5.2.3 | 5 | astra-w22 | low | S |
| 5.5.2.3.2 | PriorData.first provides a later or equal first payment | 5.5.2.3 | 5 | astra-w22 | low | S |
| 5.5.2.3.3 | PriorData.kept transfers earlier retained places | 5.5.2.3 | 5 | astra-w22 | low | S |
| 5.5.2.3.4 | priorActive combines reachedSign, transferred prefix and agreement | 5.5.2.3 | 5 | astra-w22 | low | S |
| 5.5.2.3.5 | Apply PriorData.write at the active earlier sign | 5.5.2.3 | 5 | astra-w22 | low | S |
| 5.5.2.4 | coupled transports fresh reads without input | 5.5.2 | 5 | astra-w22 | low | S |
| 5.5.2.4.1 | Obtain Coupled from OnDraw for this usable trial | 5.5.2.4 | 5 | astra-w22 | low | S |
| 5.5.2.4.2 | trialFresh uses the coupling at a fresh query | 5.5.2.4 | 5 | astra-w22 | low | S |
| 5.5.2.5 | other transports remaining instructions | 5.5.2 | 5 | astra-w22 | low | S |
| 5.5.2.6 | apart excludes sign and star at one index | 5.5.2 | 5 | astra-w22 | low | S |
| 5.5.2.7 | ordinal identifies call numbers from equal sign times | 5.5.2 | 5 | astra-w22 | low | S |
| 5.5.2.7.1 | reachedNumber transports the real ordinal to the trial time | 5.5.2.7 | 5 | astra-w22 | low | S |
| 5.5.2.7.2 | Compare two places reaching the same sign time | 5.5.2.7 | 5 | astra-w22 | low | S |
| 5.5.2.8 | padding exhibits a paid window for each uninterrupted sign | 5.5.2 | 5 | astra-w22 | low | S |
| 5.5.2.9 | middle yields mid and a unique decoder on the first divergent hit | 5.5.2 | 5 | astra-w22 | low | S |
| 5.5.3 | NonceSlots charges middle hits or disjoint padded sign intervals | 5.5 | 5 | astra-w22 | low | S |
| 5.5.3.1 | Check 15 ≤ 26 for weakening the capped payment allowance | 5.5.3 | 2 | astra-w22 | low | S |
| 5.5.3.2 | Transport the sign windows to the physical 3115008 padding charge | 5.5.3 | 5 | astra-w22 | low | S |
| 5.6 | Select the prior signing record before revealing the secret | 5 | 1 | astra-w22 | high | L |
| 5.6.1 | returnPrior produces the selector from ReturnAgreement and domain coverage | 5.6 | 5 | astra-w22 | low | S |
| 5.6.1.1 | Prove inside for trialSites a Q | 5.6.1 | 0 | astra-w22 | low | S |
| 5.6.1.2 | Prove messages for every salt and message | 5.6.1 | 0 | astra-w22 | low | S |
| 5.6.1.3 | ReturnChoice.record and necessary force all compatible actual returns | 5.6.1 | 5 | astra-w22 | low | S |
| 5.6.1.4 | returnsOfShots gives Salts and BytesAgree from ShotTransfer and HeadAgreement | 5.6.1 | 5 | astra-w22 | low | S |
| 5.6.1.4.1 | ReturnPicks and ReturnWinner expose a successful chosen visit | 5.6.1.4 | 5 | astra-w22 | low | S |
| 5.6.1.4.2 | ReturnBlocked records the failure stage for an earlier paid pick | 5.6.1.4 | 5 | astra-w22 | low | S |
| 5.6.1.4.3 | ReturnSingle.notBlocked excludes success at that same stage | 5.6.1.4 | 5 | astra-w22 | low | S |
| 5.6.1.4.4 | transfersOfShots transports the earlier success to contradict the block | 5.6.1.4 | 5 | astra-w22 | low | S |
| 5.6.1.4.5 | Instantiate ShotTransfer for both compatible histories using 5.7.1 | 5.6.1.4 | 0 | astra-w22 | high | L |
| 5.6.1.4.6 | Instantiate HeadAgreement for both receipts using 5.7.4 | 5.6.1.4 | 0 | astra-w22 | high | L |
| 5.6.2 | Source.fitted supplies Fits for actual retained trials under runMatch | 5.6 | 5 | astra-w22 | low | S |
| 5.6.2.1 | runMatch attaches the common menu and identifies active | 5.6.2 | 5 | astra-w22 | low | S |
| 5.6.2.2 | Match installed seeds to the source via the attached row | 5.6.2 | 5 | astra-w22 | low | S |
| 5.6.2.3 | activeTop identifies the successful root pair | 5.6.2 | 5 | astra-w22 | low | S |
| 5.6.2.4 | saltMem and msgMem cover salt and message coordinates | 5.6.2 | 5 | astra-w22 | low | S |
| 5.6.2.5 | drawKeeps supplies Keeps for D | 5.6.2 | 5 | astra-w22 | low | S |
| 5.6.2.6 | installedCoeff supplies CoeffAt on the physical raw table | 5.6.2 | 5 | astra-w22 | low | S |
| 5.6.2.7 | Identify point with point2752 | 5.6.2 | 5 | astra-w22 | low | S |
| 5.6.2.8 | Transport SaltAt along equality of the signing salt function | 5.6.2 | 5 | astra-w22 | low | S |
| 5.6.3 | Pack the issued key at a retained head | 5.6 | 5 | astra-w22 | med | S |
| 5.6.3.1 | paidPack uses the terminal head | 5.6.3 | 5 | astra-w22 | low | S |
| 5.6.3.2 | bankPack uses from_result | 5.6.3 | 5 | astra-w22 | low | S |
| 5.6.3.3 | Tie the packed record to the installed last writer | 5.6.3 | 0 | astra-w22 | med | M |
| 5.7 | Compare two physically compatible trials | 5 | 1 | astra-w22 | high | L |
| 5.7.1 | Transport a normalized shot across secrets | 5.7 | 1 | astra-w22 | high | L |
| 5.7.1.1 | normalizedShot converts an arbitrary salt success to a firstPaid shot | 5.7.1 | 5 | astra-w22 | low | S |
| 5.7.1.1.1 | retainedIndexed selects the retained singleton | 5.7.1.1 | 5 | astra-w22 | low | S |
| 5.7.1.1.2 | off_agree identifies the normalized result | 5.7.1.1 | 5 | astra-w22 | low | S |
| 5.7.1.2 | Transport successful owner replay across secrets via 2.4 and 5.7.2 | 5.7.1 | 0 | astra-w22 | high | L |
| 5.7.1.3 | Compare carry values in two runs before invoking owner replay | 5.7.1 | 0 | astra-w22 | med | M |
| 5.7.1.4 | Transport the winning shot back to the other actual payment | 5.7.1 | 0 | astra-w22 | med | M |
| 5.7.1.5 | Specialize ShotTransfer to two retained outputs at the same message | 5.7.1 | 1 | astra-w22 | med | M |
| 5.7.1.5.1 | receiptOf gives l.At for the source trial at its issuedKey | 5.7.1.5 | 5 | astra-w22 | low | S |
| 5.7.1.5.2 | makeShot produces the source FirstTrial at the accepted digest and place | 5.7.1.5 | 5 | astra-w22 | low | S |
| 5.7.1.5.3 | makeShot produces the target FirstTrial at the source digest and place | 5.7.1.5 | 5 | astra-w22 | low | S |
| 5.7.1.5.4 | Produce a target Reading and Shot for each source Reading with Shot | 5.7.1.5 | 0 | astra-w22 | high | L |
| 5.7.2 | Establish the upper gate across distinct secret keys | 5.7 | 1 | astra-w22 | high | L |
| 5.7.2.1 | Compare raw coefficients from both compatible sources | 5.7.2 | 0 | astra-w22 | med | M |
| 5.7.2.2 | Compare prescribed chain packets for two different keys | 5.7.2 | 0 | astra-w22 | high | L |
| 5.7.2.3 | Compare Builder source words across keys at a common layer and tree | 5.7.2 | 1 | astra-w22 | high | L |
| 5.7.2.3.1 | Prove equal tree register for the matched pair of builder calls | 5.7.2.3 | 0 | astra-w22 | med | M |
| 5.7.2.3.2 | Extract both Leaf.Built witnesses from Builder.cut at that tree | 5.7.2.3 | 0 | astra-w22 | med | M |
| 5.7.2.3.3 | Compute the common group f/12, in-group index f%12 and offset 8k | 5.7.2.3 | 2 | astra-w22 | low | S |
| 5.7.2.3.4 | Compare both group cuts and identify their respective seed words | 5.7.2.3 | 0 | astra-w22 | med | M |
| 5.7.2.3.5 | Lift single-leaf equality through two Batch traces with different hashes and seeds | 5.7.2.3 | 1 | astra-w22 | high | L |
| 5.7.2.3.5.1 | Split both traces at the same next leaf using Batch.split and size | 5.7.2.3.5 | 0 | astra-w22 | med | M |
| 5.7.2.3.5.2 | Use each Batch.frame independently to preserve the current triple | 5.7.2.3.5 | 0 | astra-w22 | med | M |
| 5.7.2.3.5.3 | Recur at the next common index for later triples | 5.7.2.3.5 | 0 | astra-w22 | med | M |
| 5.7.2.3.5.4 | Prove cross-key ResultLeaf equality for the current triple | 5.7.2.3.5 | 1 | astra-w22 | high | L |
| 5.7.2.3.5.4.1 | Relate the initial polynomial words by shared coefficients despite distinct seeds | 5.7.2.3.5.4 | 0 | astra-w22 | high | L |
| 5.7.2.3.5.4.2 | Compare leaf, offset and index at chain entry | 5.7.2.3.5.4 | 0 | astra-w22 | med | M |
| 5.7.2.3.5.4.3 | Transport CAgree across both Via traces using only matched prescribed packets | 5.7.2.3.5.4 | 0 | astra-w22 | high | L |
| 5.7.2.3.5.4.4 | Read the equal endpoint via source_off and the two output dispatches | 5.7.2.3.5.4 | 0 | astra-w22 | med | M |
| 5.7.2.3.6 | Transport both stored triples back to the logical source address | 5.7.2.3 | 0 | astra-w22 | low | S |
| 5.7.2.4 | Compare both cuts and reconstructed upper reads | 5.7.2 | 0 | astra-w22 | med | M |
| 5.7.2.5 | Show agreement for two distinct digest inputs where the callback needs it | 5.7.2 | 0 | astra-w22 | high | L |
| 5.7.3 | Transport offer tag 4 replies across the cut | 5.7 | 1 | astra-w22 | med | M |
| 5.7.3.1 | DirectGate.read handles recorded tag 4 and fixed nonchain tag 0 | 5.7.3 | 5 | astra-w22 | low | S |
| 5.7.3.1.1 | Physical.word_zero and shape_disj exclude the low-byte gate | 5.7.3.1 | 5 | astra-w22 | low | S |
| 5.7.3.1.2 | Packets.offer_class classifies the offer | 5.7.3.1 | 5 | astra-w22 | low | S |
| 5.7.3.2 | Extend recorded and fixed in directInput and prove Fits | 5.7.3 | 0 | astra-w22 | med | M |
| 5.7.3.3 | Compare the original and normalized firstHash on tag 4 | 5.7.3 | 0 | astra-w22 | med | M |
| 5.7.3.4 | Compare the two offer traces at 2.5 | 5.7.3 | 0 | astra-w21 | med | M |
| 5.7.4 | Prove byte equality for a common ticket in two trials | 5.7 | 1 | astra-w22 | high | L |
| 5.7.4.1 | Receipt.At.shared identifies salt, word, roots, accepted digest, place, profile and across | 5.7.4 | 5 | astra-w22 | low | S |
| 5.7.4.2 | Receipt.Shared.sameBytes reduces equality to Fields and readout | 5.7.4 | 5 | astra-w22 | low | S |
| 5.7.4.2.1 | Identify the left payload as some z from its receipt | 5.7.4.2 | 5 | astra-w22 | low | S |
| 5.7.4.2.2 | Identify the right payload as some y from its receipt | 5.7.4.2 | 5 | astra-w22 | low | S |
| 5.7.4.2.3 | Receipt.Shared.reads combines both sets of recorded fields | 5.7.4.2 | 5 | astra-w22 | low | S |
| 5.7.4.3 | Compare saved slots in the two heaps | 5.7.4 | 0 | astra-w22 | high | L |
| 5.7.4.4 | Compare left outputs | 5.7.4 | 0 | astra-w22 | med | M |
| 5.7.4.5 | Compare right outputs | 5.7.4 | 0 | astra-w22 | med | M |
| 5.7.4.6 | Compare every bank word | 5.7.4 | 0 | astra-w22 | med | M |
| 5.7.4.7 | Compare every nonce word | 5.7.4 | 0 | astra-w22 | med | M |
| 5.7.4.8 | Compare ring readouts | 5.7.4 | 0 | astra-w22 | high | L |
| 5.7.4.9 | Compare every leaf word | 5.7.4 | 0 | astra-w22 | med | M |
| 5.7.4.10 | Compare all sibling outputs | 5.7.4 | 0 | astra-w22 | high | L |
| 5.7.4.11 | Handle different messages sharing the ticket | 5.7.4 | 0 | astra-w22 | med | M |
| 5.7.5 | Deduce equal salt for the same message across distinct keys | 5.7 | 1 | astra-w22 | med | M |
| 5.7.5.1 | Order the two selected payments on the common schedule | 5.7.5 | 0 | astra-w22 | med | M |
| 5.7.5.2 | Apply the cross-trial exclusion of 5.6 to the strict case | 5.7.5 | 0 | astra-w22 | med | M |
| 5.8 | Instantiate R9 release, StepsOff and signal on the actual verifier | 5 | 1 | astra-w22 | high | L |
| 5.8.1 | Identify the winning verifier trace | 5.8 | 1 | astra-w22 | med | L |
| 5.8.1.1 | ReaderWinningLog, Machine, Walk and Pad expose the winning execution | 5.8.1 | 5 | astra-w22 | low | S |
| 5.8.1.2 | Specialize execution to the switched program inputs and final memory | 5.8.1 | 0 | astra-w22 | med | M |
| 5.8.1.3 | Use the corrected physical cursor over 144 rows | 5.8.1 | 4 | astra-w22 | low | S |
| 5.8.1.3.1 | Compute 0x70000 + 144 × 24 = 0x70d80 | 5.8.1.3 | 2 | astra-w22 | low | S |
| 5.8.2 | Collect actual passing packets and query times | 5.8 | 1 | astra-w22 | med | L |
| 5.8.2.1 | ReaderPassingMachine, Queries and Start recover initial queries | 5.8.2 | 5 | astra-w22 | low | S |
| 5.8.2.2 | PassingPairs and Plain recover pair and plain reads | 5.8.2 | 5 | astra-w22 | low | S |
| 5.8.2.3 | PassingLower, Load and Owner recover lower operands | 5.8.2 | 5 | astra-w22 | low | S |
| 5.8.2.4 | PassingUnary and Layer recover unary chains | 5.8.2 | 5 | astra-w22 | low | S |
| 5.8.2.5 | PassingRing, Sibling and Path expose the final path | 5.8.2 | 5 | astra-w22 | low | S |
| 5.8.2.6 | Identify these queries with the physical tape and verifier observation order | 5.8.2 | 0 | astra-w22 | med | M |
| 5.8.3 | Connect retained issues to valid release history | 5.8 | 1 | astra-w22 | high | L |
| 5.8.3.1 | CreationTable.joined and selected link retained columns and cuts | 5.8.3 | 5 | astra-w22 | low | S |
| 5.8.3.2 | Front.selectedOfRecords obtains the chosen records | 5.8.3 | 5 | astra-w22 | low | S |
| 5.8.3.3 | ReaderReleaseTrace.valid preserves validity of historyCore | 5.8.3 | 5 | astra-w22 | low | S |
| 5.8.3.4 | ReaderReleaseTrace.later gives growth under one history update | 5.8.3 | 5 | astra-w22 | low | S |
| 5.8.3.5 | Bind signed to the actual paid ticket and returned bytes | 5.8.3 | 0 | astra-w22 | high | L |
| 5.8.3.5.1 | ReaderReleaseTrace.signed extracts the issue and its chosen salt | 5.8.3.5 | 5 | astra-w22 | low | S |
| 5.8.3.5.2 | Identify chosen with the actual retained choice at the issue | 5.8.3.5 | 0 | astra-w22 | high | L |
| 5.8.3.5.3 | Compare two outputs at a shared salt and message using physical operand equality | 5.8.3.5 | 0 | astra-w22 | high | L |
| 5.8.3.6 | ReaderReleaseTrace.seen gives an observed or signed frame given read and present | 5.8.3 | 5 | astra-w22 | low | S |
| 5.8.3.7 | Show an identical issued frame contradicts freshness of the winning output | 5.8.3 | 0 | astra-w22 | high | L |
| 5.8.4 | Descend backwards from the top output to an unsigned core or a charged event | 5.8 | 4 | astra-w22 | med | M |
| 5.8.4.1 | Rule out a free unmarked top output absent the corresponding hit | 5.8.4 | 0 | astra-w22 | med | M |
| 5.8.4.2 | Follow prescribed-to-prescribed transitions through repeat or merge | 5.8.4 | 0 | astra-w22 | med | M |
| 5.8.4.3 | Account for the mixed free-to-prescribed transition | 5.8.4 | 0 | astra-w22 | med | M |
| 5.8.4.4 | Split all-free paths into ordered first reads and the inversions in 5.9 | 5.8.4 | 0 | astra-w22 | med | M |
| 5.8.4.5 | Descend the 46 lower rows through pair and unary first reads | 5.8.4 | 0 | astra-w22 | med | M |
| 5.8.4.6 | Exclude Id and Mem contradictions at actual first reads | 5.8.4 | 0 | astra-w22 | med | M |
| 5.8.4.7 | Invoke InC.mate, leaf and join grant closure on the actual history | 5.8.4 | 0 | astra-w22 | med | M |
| 5.8.5 | Construct so for positive Keep, no inputs, full agreement and no residual events | 5.8 | 1 | astra-w22 | high | L |
| 5.8.5.1 | ReaderReleaseRows.PacketRows.steps yields the descent steps from rows | 5.8.5 | 5 | astra-w22 | low | S |
| 5.8.5.2 | Instantiate P, xsA and yA from the heard core | 5.8.5 | 0 | astra-w22 | med | M |
| 5.8.5.3 | Prove all packet-row premises off I, L and η | 5.8.5 | 0 | astra-w22 | high | L |
| 5.8.5.3.1 | Define A, B and Id from the issued and passing operands | 5.8.5.3 | 0 | astra-w22 | med | M |
| 5.8.5.3.2 | Prove lastB by identifying B 45 with 13 plus the terminal cut | 5.8.5.3 | 0 | astra-w22 | med | M |
| 5.8.5.3.3 | Prove start at both row-zero sites and degree zero | 5.8.5.3 | 0 | astra-w22 | med | M |
| 5.8.5.3.4 | Supply unary for the sibling below cutDeg | 5.8.5.3 | 0 | astra-w22 | high | L |
| 5.8.5.3.5 | Supply unary for the active site below B j | 5.8.5.3 | 0 | astra-w22 | high | L |
| 5.8.5.3.6 | Supply pair for j below 45 and both successor bits | 5.8.5.3 | 0 | astra-w22 | high | L |
| 5.8.5.3.7 | Prove actual by realizing each needed read in the winning trace | 5.8.5.3 | 0 | astra-w22 | med | M |
| 5.8.6 | Establish signal from the scan event even on residual trials | 5.8 | 1 | astra-w22 | high | L |
| 5.8.6.1 | Identify an unsigned heard matching frame with the η observation | 5.8.6 | 0 | astra-w22 | med | M |
| 5.8.6.1.1 | ReaderReleaseTrace.signal reduces the assertion to read, present, covered and noIssue | 5.8.6.1 | 5 | astra-w22 | low | S |
| 5.8.6.1.2 | Prove read for the actual framed message query in es | 5.8.6.1 | 0 | astra-w22 | med | M |
| 5.8.6.1.3 | Prove present for the same salt and message in T | 5.8.6.1 | 0 | astra-w22 | med | M |
| 5.8.6.1.4 | Derive covered from the gathered event on the actual branch | 5.8.6.1 | 0 | astra-w22 | high | L |
| 5.8.6.1.5 | Derive noIssue from 5.8.3.7 for every prior issue | 5.8.6.1 | 0 | astra-w22 | high | L |
| 5.8.6.2 | On I or L choose xsA empty, making the event premise impossible | 5.8.6 | 3 | astra-w22 | low | S |
| 5.8.6.2.1 | Uniform2752PlayerPathKeepG.event_nil excludes the scan event for any point and answer | 5.8.6.2 | 6 | astra-w22 | low | S |
| 5.8.6.2.2 | Unfold StepsOff to use the actual list only off I and L | 5.8.6.2 | 0 | astra-w22 | low | S |
| 5.9 | Supply hL_pop on the pre-exchange tape population | 5 | 1 | astra-w22 | med | L |
| 5.9.1 | hL_pop_of_preExchange combines hcov, hnt and hpair | 5.9 | 6 | astra-w22 | low | S |
| 5.9.1.1 | Build equiv from E₀ × Tp N to Ω₀ and redo exchange for each suffix | 5.9.1 | 0 | astra-w22 | med | M |
| 5.9.1.2 | Check hN by comparing the physical horizon with 2^127 | 5.9.1 | 2 | astra-w22 | low | S |
| 5.9.1.3 | Show hUs projects to UsE | 5.9.1 | 0 | astra-w22 | med | M |
| 5.9.1.4 | Define L false off Us for hL_off | 5.9.1 | 0 | astra-w22 | low | S |
| 5.9.2 | hcov covers the nonterminal match or a time inversion | 5.9 | 3 | astra-w22 | med | M |
| 5.9.2.1 | Identify the free first-read indices a,b,c | 5.9.2 | 0 | astra-w22 | med | M |
| 5.9.2.2 | Split unequal times into the four inversion cases or ordered reads | 5.9.2 | 0 | astra-w22 | low | S |
| 5.9.3 | hnt prices a nonterminal match by floorQ² | 5.9 | 3 | astra-w22 | med | M |
| 5.9.3.1 | Prove the test predictable before word i | 5.9.3 | 0 | astra-w22 | med | M |
| 5.9.3.2 | Count the possible word completions fixing the intermediate | 5.9.3 | 0 | astra-w22 | med | M |
| 5.9.4 | hpair costs floorQ² (h2_2752 + 3 h3_2752) | 5.9 | 3 | astra-w22 | med | M |
| 5.9.4.1 | Double b<a pays terminal at b and link at a | 5.9.4 | 0 | astra-w22 | med | M |
| 5.9.4.2 | Triple c<b pays terminal at c and link at b | 5.9.4 | 0 | astra-w22 | med | M |
| 5.9.4.3 | Triple b<a<c pays link at a then the successor of b after a | 5.9.4 | 0 | astra-w22 | med | M |
| 5.9.4.4 | Triple b<c<a pays the successor of b before a then link at a | 5.9.4 | 0 | astra-w22 | med | M |
| 5.9.4.5 | Show the predictable first-successor indicators sum to at most one | 5.9.4 | 0 | astra-w22 | med | M |
| 5.9.4.6 | Recover the full earlier intermediate from the fixed packet for the link count | 5.9.4 | 0 | astra-w22 | med | M |
| 5.10 | Account for section 5 in the 32 MiB source closure | 5 | 1 | astra-w22 | med | M |
| 5.10.1 | Enumerate reachable nonce and reader modules from the switched root | 5.10 | 0 | astra-w22 | med | M |
| 5.10.2 | Count their incremental source bytes after deduplication with other sections | 5.10 | 0 | astra-w22 | low | S |
| 5.10.3 | Reconcile byte totals with the global closure | 5.10 | 0 | astra-w22 | med | M |
| 5.11 | Account for section 5 in the 10 h verification gate | 5 | 1 | astra-w22 | med | M |
| 5.11.1 | Obtain queue measurements for all reachable section modules | 5.11 | 0 | astra-w22 | med | M |
| 5.11.2 | Reconcile the measured contribution with the root verification schedule | 5.11 | 0 | astra-w22 | med | M |
| 5.12 | Check the 24 GiB per-module limit | 5 | 1 | astra-w22 | med | M |
| 5.12.1 | Collect peak memory for each reachable section module via the queue | 5.12 | 0 | astra-w22 | med | M |
| 5.12.2 | Verify the maximum and remeasure any split modules | 5.12 | 0 | astra-w22 | med | M |

## 6. Retained, interior and late bills

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 6 | Supply retain, joint and late to images2752_low_bill_of_bands | 1.2 | 5 | astra-w17 | med | M |
| 6.1 | retain via retain_of_numerators at F=1136 gives ∑ retainedAt ≤ 1136.123 | 6 | 5 | astra-w17 | med | M |
| 6.1.1 | retainOfCommon consumes CommonPairRows and dutyPrice at the installed grid | 6.1 | 5 | astra-w17 | low | S |
| 6.1.1.1 | Uniform2752RetainAssembly.retainOfCommon | 6.1.1 | 6 | astra-w17 | low | S |
| 6.1.1.2 | CommonPairRows follows by applying direct_budget to 6.1.2 | 6.1.1 | 5 | astra-w17 | low | S |
| 6.1.1.2.1 | directLimit divides pairTicks·2^512 down by 10^6 so direct_budget by Nat.div_mul_le_self | 6.1.1.2 | 5 | astra-w17 | low | S |
| 6.1.1.3 | source_walk gives dutyPrice ≤ 117578906/10^6 | 6.1.1 | 5 | astra-w17 | low | S |
| 6.1.1.3.1 | WidthRows via FixedUnit.receipts on bound 6.1.3 and pay first_budget | 6.1.1.3 | 5 | astra-w17 | low | S |
| 6.1.1.3.1.1 | first_budget by floor division of widthTicks times the population denominator | 6.1.1.3.1 | 5 | astra-w17 | low | S |
| 6.1.1.3.1.2 | FixedUnit.total_eq identifies the rational cost after cancelling the positive population unit | 6.1.1.3.1 | 5 | astra-w17 | low | S |
| 6.1.1.3.1.2.1 | positive_unit for every installed width and load by positivity of its factors | 6.1.1.3.1.2 | 5 | astra-w17 | low | S |
| 6.1.1.3.2 | source_joined sums the three widths at sourceCuts for q≥6 | 6.1.1.3 | 5 | astra-w17 | low | S |
| 6.1.1.3.2.1 | joined_eq_sum at settingsAt up to load 19 | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.2 | Sources.joined_large and flightUpper give eight subtotals for larger loads via entire | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.2.1 | Capped.validated supplies Correct grid | 6.1.1.3.2.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.2.2 | flightUpper uses the Check and ready proofs of 6.1.1.3.2.3–4 | 6.1.1.3.2.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.2.3 | entire bounds the measured cost by the eight subtotals | 6.1.1.3.2.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3 | Reuse.check_grid verifies the cuts | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1 | check_of_links applies tests_all for every requested stage | 6.1.1.3.2.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.1 | la identifies grid.a with Cube16B1.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.2 | lb identifies grid.b with Cube32B1.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.3 | lc identifies grid.c with Cube64B1.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.4 | lm identifies grid.m with Cube16B7.data by reflexivity | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.5 | curve_cube and LeanBridge.stage dispatch early widths and shared late book | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.3.1.6 | seed_bound for q≤28 and u in {16,32,64} | 6.1.1.3.2.3.1 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4 | Reuse.ready_grid supplies grid readiness | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.1 | ready_of_links uses the same la, lb, lc, lm identities at 6.1.1.3.2.3.1 | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.2 | mass_lt_all bounds every saved mass from cubes and seed | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.3 | tests_all and reflexivity produce Stream.Saved | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.4 | column_lt controls each gross column of the eligible state | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.4.5 | fromSaved combines the column bounds and the saved stream | 6.1.1.3.2.4 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.5 | glue combines structural subtotal bound and three width bounds | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.6 | joinedBound gives measured t ≤ joined t | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.2.7 | RetainRefinedCaps2752.ticks sums widthTicks by reduction at q≥6 | 6.1.1.3.2 | 6 | astra-w17 | low | S |
| 6.1.1.3.3 | paidThree, paidFourOnce and FiveCandidate.paidFive cover q=3,4,5 | 6.1.1.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.3.1 | paidThree at q=3 gives measured 2 ≤ 350957700/10^9 | 6.1.1.3.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.3.2 | paidFourOnce at q=4 gives measured 3 ≤ 54626071/10^9 | 6.1.1.3.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.3.3 | FiveCandidate.paidFive at q=5 gives measured 4 ≤ 976935797/10^9 | 6.1.1.3.3 | 6 | astra-w17 | low | S |
| 6.1.1.3.4 | q≤2 has zero forward rate and refinedSum fits the duty budget by finite arithmetic | 6.1.1.3 | 5 | astra-w17 | low | S |
| 6.1.1.3.5 | measuredBound supplies the measured sum bound for dutyPrice | 6.1.1.3 | 6 | astra-w17 | low | S |
| 6.1.2 | DirectNumerators for t=q−1 from final_sound.1 and 6.1.4 | 6.1 | 3 | astra-w17 | med | M |
| 6.1.2.1 | direct_checked turns DirectChecks into commonPairRow ≤ directLimit/2^512 | 6.1.2 | 5 | astra-w17 | low | S |
| 6.1.2.1.1 | Substitute packedNat_eq, jointNat_eq and pooledNat_eq in PackedChecks | 6.1.2.1 | 5 | astra-w17 | low | S |
| 6.1.2.1.1.1 | SourceCertificate.certificate_iff extracts PackedChecks by List.all and Boolean conjunction | 6.1.2.1.1 | 5 | astra-w17 | low | S |
| 6.1.2.1.2 | sourceRow_le bounds commonPairRow via the upper prefix and terminal ranks | 6.1.2.1 | 5 | astra-w17 | low | S |
| 6.1.2.1.2.1 | upper applies at 3≤q | 6.1.2.1.2 | 5 | astra-w17 | low | S |
| 6.1.2.1.2.2 | ledger uses allRanks, HistU16B8N1.checked and positive scale 2^500 | 6.1.2.1.2 | 5 | astra-w17 | low | S |
| 6.1.2.1.2.3 | commonPrefix_mono uses terminalNat_eq on sound nonzero starts and zero otherwise | 6.1.2.1.2 | 5 | astra-w17 | low | S |
| 6.1.2.1.3 | direct_eq combines the three widths using source_sum and combine_three | 6.1.2.1 | 5 | astra-w17 | low | S |
| 6.1.2.1.4 | directDen_pos by widthDen and three positive root units | 6.1.2.1 | 5 | astra-w17 | low | S |
| 6.1.2.2 | All active direct conjuncts of finalRow by load | 6.1.2 | 3 | astra-w17 | med | S |
| 6.1.2.2.1 | q=3 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.2 | q=4 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.3 | q=5 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.4 | q=6 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.5 | q=7 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.6 | q=8 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.7 | q=9 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.8 | q=10 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.9 | q=11 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.10 | q=12 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.11 | q=13 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.12 | q=14 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.13 | q=15 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.14 | q=16 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.15 | q=17 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.16 | q=18 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.17 | q=19 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.18 | q=20 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.19 | q=21 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.20 | q=22 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.21 | q=23 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.22 | q=24 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.23 | q=25 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.24 | q=26 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.25 | q=27 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.2.2.26 | q=28 check zeroNat t · 2^512 ≤ directLimit t · directDen t | 6.1.2.2 | 2 | astra-w17 | med | S |
| 6.1.3 | WalkNumerators for t=q−1 from final_sound.2 and 6.1.4 | 6.1 | 3 | astra-w17 | med | M |
| 6.1.3.1 | walk_checked converts WalkChecks to FixedUnit.total ≤ firstLimit | 6.1.3 | 5 | astra-w17 | low | S |
| 6.1.3.1.1 | checkWidths_iff and certificate_iff unpack three checks at each active load | 6.1.3.1 | 5 | astra-w17 | low | S |
| 6.1.3.1.1.1 | Extract each width by the protected weights in the triple check | 6.1.3.1.1 | 5 | astra-w17 | low | S |
| 6.1.3.1.1.1.1 | separateWalk_eq follows by unionScore_eq and expansion of the three protected weights | 6.1.3.1.1.1 | 5 | astra-w17 | low | S |
| 6.1.3.1.2 | FixedUnit.content_score identifies each scoreContent with its total | 6.1.3.1 | 5 | astra-w17 | low | S |
| 6.1.3.2 | All active finalWidths conjuncts by load and width | 6.1.3 | 3 | astra-w17 | med | S |
| 6.1.3.2.1 | q=6, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.2 | q=6, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.3 | q=6, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.4 | q=7, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.5 | q=7, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.6 | q=7, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.7 | q=8, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.8 | q=8, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.9 | q=8, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.10 | q=9, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.11 | q=9, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.12 | q=9, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.13 | q=10, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.14 | q=10, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.15 | q=10, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.16 | q=11, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.17 | q=11, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.18 | q=11, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.19 | q=12, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.20 | q=12, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.21 | q=12, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.22 | q=13, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.23 | q=13, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.24 | q=13, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.25 | q=14, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.26 | q=14, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.27 | q=14, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.28 | q=15, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.29 | q=15, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.30 | q=15, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.31 | q=16, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.32 | q=16, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.33 | q=16, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.34 | q=17, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.35 | q=17, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.36 | q=17, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.37 | q=18, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.38 | q=18, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.39 | q=18, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.40 | q=19, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.41 | q=19, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.42 | q=19, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.43 | q=20, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.44 | q=20, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.45 | q=20, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.46 | q=21, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.47 | q=21, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.48 | q=21, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.49 | q=22, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.50 | q=22, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.51 | q=22, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.52 | q=23, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.53 | q=23, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.54 | q=23, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.55 | q=24, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.56 | q=24, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.57 | q=24, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.58 | q=25, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.59 | q=25, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.60 | q=25, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.61 | q=26, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.62 | q=26, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.63 | q=26, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.64 | q=27, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.65 | q=27, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.66 | q=27, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.67 | q=28, width 16 check singleWalk t 0 ≤ firstLimit t 0 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.68 | q=28, width 32 check singleWalk t 1 ≤ firstLimit t 1 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.3.2.69 | q=28, width 64 check singleWalk t 2 ≤ firstLimit t 2 | 6.1.3.2 | 2 | astra-w17 | med | S |
| 6.1.4 | final_sound transports the two sets of comparisons 6.1.2.2 and 6.1.3.2 to numeratorCertificate | 6.1 | 5 | astra-w17 | low | S |
| 6.1.4.1 | h of final_sound is finalCertificate=true by List.all over 28 rows | 6.1.4 | 5 | astra-w17 | low | S |
| 6.1.4.1.1 | q<3 skips both tests and q=3 through 5 skips the width test by reduction | 6.1.4.1 | 5 | astra-w17 | low | S |
| 6.1.4.2 | Transport by rewriting the following equalities in order | 6.1.4 | 5 | astra-w17 | low | S |
| 6.1.4.2.1 | final_eq rewrites the certificate to scanCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.2 | scan_eq rewrites the certificate to selectedCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.3 | selected_eq rewrites the certificate to zeroPeakCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.4 | zeroPeak_eq rewrites the certificate to sliceCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.5 | slice_eq rewrites the certificate to wordCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.6 | word_eq rewrites the certificate to quickCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.7 | quick_eq rewrites the certificate to adaptiveCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.8 | adaptiveCertificate_eq rewrites the certificate to centralCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.9 | central_eq rewrites the certificate to fusedCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.10 | fused_eq rewrites the certificate to reducedCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.1.4.2.11 | reduced_eq rewrites the certificate to numeratorCertificate | 6.1.4.2 | 5 | astra-w17 | low | S |
| 6.2 | joint gives 2^20·totalCost exactRows ≤ 2530580843 via ticketJoint at 4271/2 | 6 | 3 | astra-w17 | med | L |
| 6.2.1 | ticketJoint reduces to checks 6.2.2 and price 6.2.3 at the same kernel | 6.2 | 5 | astra-w17 | low | S |
| 6.2.1.1 | integrated specializes unroundedJoint to the physical ticket source | 6.2.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.1 | unroundedPair sums SourceCheck.bound across cases selected with S.covers on the event | 6.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.1 | Uniform2752InteriorJointPaths.Family.cover gives the simultaneous path cover from family fields | 6.2.1.1.1 | 6 | astra-w17 | low | S |
| 6.2.1.1.1.2 | ParamSource.tapeFacts supplies the actual first failure date, first book and slot facts | 6.2.1.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.2.1 | firstLimit gives triple lower date 5−k from minimality | 6.2.1.1.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.2.2 | bookFirst combines large arcs with clipped legal small tuples | 6.2.1.1.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.2.3 | bookSlotFacts uses completeAtLoad for the late tariff keys | 6.2.1.1.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.2.3.1 | completeEverywhere by distinct base-five keys under bounded splitting | 6.2.1.1.1.2.3 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.3 | fromTickets fixes near placement and any compulsory arrival from the least occupying helper | 6.2.1.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.3.1 | actualLabels obtains term-indexed witnesses without assuming at most four sites | 6.2.1.1.1.3 | 5 | astra-w17 | low | S |
| 6.2.1.1.1.3.2 | Classify first oriented turn into direct, outer, entry or arrival by finite frame cases | 6.2.1.1.1.3 | 5 | astra-w17 | low | S |
| 6.2.1.1.2 | exactTotal adds spill to the once-scaled selected sum | 6.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.1.2.1 | spill_ceil_sum gives 3752528 ticks | 6.2.1.1.2 | 6 | astra-w17 | low | S |
| 6.2.1.1.2.2 | (4271·2^19−3752528)·256 = 572283269120 | 6.2.1.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.2 | SourceCheck.bound derives each averaged fibre bound via Certificate | 6.2.1 | 5 | astra-w17 | low | S |
| 6.2.1.2.1 | sourceSlices converts Quoted by guardStrings with physical offsets | 6.2.1.2 | 5 | astra-w17 | low | S |
| 6.2.1.2.1.1 | TokenSlice.bound via slice_bound and Histories.paid after prefix pruning | 6.2.1.2.1 | 5 | astra-w17 | low | S |
| 6.2.1.2.1.1.1 | Geometry.toPrefix uses localBudget and latest_spec for free sites and recorded incoming edges | 6.2.1.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.2.1.1.2 | The empty support case pays zero by inactive with nonnegative weights | 6.2.1.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.1.2.2 | PhysicalDate.check gives a checked row from Ends, EntryFit, MixFit and b<11 | 6.2.1.2 | 6 | astra-w17 | low | S |
| 6.2.1.2.3 | Uniform2752InteriorBandProgramSound.BandProof.bound prices the trace sum | 6.2.1.2 | 6 | astra-w17 | low | S |
| 6.2.2 | checks for each k and 4≤q≤28 choose one rate for all selected cases with SourceCheck | 6.2 | 1 | astra-w17 | high | L |
| 6.2.2.1 | Match one menuAt rate per pair to all charged first profiles or prove simultaneous domination | 6.2.2 | 1 | astra-w17 | high | M |
| 6.2.2.1.1 | menuExact recovers legal length and clipping identity for arbitrary rate on interiorD | 6.2.2.1 | 5 | astra-w17 | low | S |
| 6.2.2.1.1.1 | menuRoom by injecting large arcs and any legal small tuple into Fin q | 6.2.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.2.1.1.2 | loopLegal preserves size and demand bounds by induction on the remaining fuel | 6.2.2.1.1 | 5 | astra-w17 | low | S |
| 6.2.2.1.2 | Compare tuned rates across bands at fixed pair and common first set | 6.2.2.1 | 0 | astra-w17 | high | M |
| 6.2.2.2 | Fix SourceCheck.p, rate, w, phys, H and firstDate from matrixInputs and physical draw | 6.2.2 | 3 | astra-w17 | med | M |
| 6.2.2.2.1 | atDate by firstDate=c.date/4 with c.date<28 | 6.2.2.2 | 3 | astra-w17 | low | S |
| 6.2.2.2.2 | pos by guard rate numerators and positive divisors | 6.2.2.2 | 3 | astra-w17 | low | S |
| 6.2.2.2.3 | nn on all eleven steps by nonnegative row weights including inactive states | 6.2.2.2 | 3 | astra-w17 | med | S |
| 6.2.2.2.4 | ends for reversed block list and guardRate | 6.2.2.2 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.1 | blocks length equals 11 by list construction | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.2 | rows by checking mix lengths against width at reversed index | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.3 | initial equals binomial u q by evaluating the starting vector | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.4 | T0 terminal vector covers guard at zero by component comparisons | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.2.4.5 | T4 terminal vector covers guard at four by component comparisons | 6.2.2.2.4 | 3 | astra-w17 | low | S |
| 6.2.2.3 | fit at DEN_FOLD for every stored mode and position | 6.2.2 | 3 | astra-w17 | med | M |
| 6.2.2.3.1 | Response.fits_of_overflow bounds physical coefficients by stored entries | 6.2.2.3 | 6 | astra-w17 | low | S |
| 6.2.2.3.2 | Verify absence of overflow on all installed block inputs | 6.2.2.3 | 2 | astra-w17 | med | S |
| 6.2.2.4 | mix at FRONT=2^231 for first-date rows | 6.2.2 | 3 | astra-w17 | med | L |
| 6.2.2.4.1 | Bound the first-date profile sums at fixed h and near age by the common H quote | 6.2.2.4 | 3 | astra-w17 | med | M |
| 6.2.2.4.1.1 | Check integer shard shares 65535·N ≤ t·d·H including zero H | 6.2.2.4.1 | 3 | astra-w17 | med | S |
| 6.2.2.4.1.2 | Sum additive shares consistently across columns before the competing-profile maximum | 6.2.2.4.1 | 3 | astra-w17 | low | S |
| 6.2.2.4.1.3 | Check total share per key against the 257/256 allowance by integer comparison | 6.2.2.4.1 | 3 | astra-w17 | low | S |
| 6.2.2.4.2 | Compare the unscaled H table with stored mixes for all flags and destinations | 6.2.2.4 | 3 | astra-w17 | med | S |
| 6.2.2.5 | slices produce finite alphabets and Quoted on every supported trace | 6.2.2 | 1 | astra-w17 | high | L |
| 6.2.2.5.1 | Quoted.code partitions each draw by a finite block string at every trace index | 6.2.2.5 | 1 | astra-w17 | med | M |
| 6.2.2.5.1.1 | Read ordered exits, masks, first markers and guard offsets from the actual tapes | 6.2.2.5.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.1.2 | Strip exactly the compulsory label when present and retain the order of every extra | 6.2.2.5.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.1.3 | Check the 13·8·29·2 trace addresses and all boundary marks | 6.2.2.5.1 | 2 | astra-w17 | low | S |
| 6.2.2.5.2 | Quoted.law gives nonnegative weight and an upper price for each finite alphabet | 6.2.2.5 | 1 | astra-w17 | med | M |
| 6.2.2.5.2.1 | Empty extra string has one term and denominator one by emptyRow | 6.2.2.5.2 | 5 | astra-w17 | low | S |
| 6.2.2.5.2.2 | mandatoryRow leaves the compulsory factor outside the rank product and divisor | 6.2.2.5.2 | 5 | astra-w17 | low | S |
| 6.2.2.5.2.3 | ordinaryRow charges the first extra separately and uses the remaining tail | 6.2.2.5.2 | 5 | astra-w17 | low | S |
| 6.2.2.5.2.4 | Check cap on each digit and nonnegative factors of all three laws | 6.2.2.5.2 | 2 | astra-w17 | med | S |
| 6.2.2.5.3 | Quoted.fit gives law.price ≤ rowWeight at each index | 6.2.2.5 | 1 | astra-w17 | high | M |
| 6.2.2.5.3.1 | Identify the entry flag, center count, previous band and next mark | 6.2.2.5.3 | 1 | astra-w17 | med | M |
| 6.2.2.5.3.1.1 | Evaluate addr on the supported trace and check transition indexing | 6.2.2.5.3.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.3.2 | Compare the joint law including multiplicities with each stored ordinary and first contribution | 6.2.2.5.3 | 0 | astra-w17 | high | M |
| 6.2.2.5.4 | Quoted.price for each string, initial subset of specified cardinality and offsets | 6.2.2.5 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1 | Construct TokenSlice.ofRecords on the entire splitDraw fibre | 6.2.2.5.4 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1.1 | Histories plan and src for all roots, terms, incoming heads and tails | 6.2.2.5.4.1 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.1.1 | Enumerate supported configurations and labels in tape order | 6.2.2.5.4.1.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.1.2 | pos from the local base formula | 6.2.2.5.4.1.1 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.1.3 | unique recovers the record from fixed terms and labels on present sites | 6.2.2.5.4.1.1 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.1.3.1 | Check reconstruction when the legacy late witness is absent and several labels can occupy a term | 6.2.2.5.4.1.1.3 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.2 | fallback label exists since q≥4 and nn follows by nonnegative common factors | 6.2.2.5.4.1 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.3 | cover by grouping every contributing description into its actual history without dropping multiplicity | 6.2.2.5.4.1 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.3.1 | Check preimages with repeated marker sites, suppressed edges and guard permutations | 6.2.2.5.4.1.3 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.4 | positive bounds normalized history mass via TapePrice.intervals | 6.2.2.5.4.1 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1.4.1 | inj gives distinct active labels per digit vector and nn bounds tests below by zero | 6.2.2.5.4.1.4 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.4.1.1 | Check disjoint active roles and group repeated uses of the same helper into one vector | 6.2.2.5.4.1.4.1 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.4.2 | vectors gives pointwise factorization after splitAll | 6.2.2.5.4.1.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.4.2.1 | Check the selected case indicator and string conditions survive the projection to outside bits | 6.2.2.5.4.1.4.2 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.4.3 | turns gives OriginalCover on disjoint bit intervals per helper | 6.2.2.5.4.1.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.4.3.1 | Check interval endpoints, shared turn, last record, guard and any empty interval | 6.2.2.5.4.1.4.3 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.4.4 | owners separates the owner tests from the remaining column average | 6.2.2.5.4.1.4 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.4.4.1 | Check per-label thresholds against splitOwners projections | 6.2.2.5.4.1.4.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.4.5 | factors covers the averaged product scaled by u^q·2^200 | 6.2.2.5.4.1.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.4.5.1 | Verify cancellation of initial, digit, turn and path denominators on all supported types | 6.2.2.5.4.1.4.5 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.5 | h supplies Model.Hyp for actual roots | 6.2.2.5.4.1 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.5.1 | B0 from denominator 2048 | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.2 | κ0 by nonnegative term weights | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.3 | δ0 by nonnegative edge charges | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.4 | a0 by nonnegative selection factors | 6.2.2.5.4.1.5 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.5 | Y0 by separating unrooted sites | 6.2.2.5.4.1.5 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.5.6 | mon by the root tag of each monomial site | 6.2.2.5.4.1.5 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.5.7 | sel bounds all terms containing a fixed set of sites | 6.2.2.5.4.1.5 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.5.7.1 | Layout.priced_sel at the physical slot layout | 6.2.2.5.4.1.5.7 | 6 | astra-w17 | low | S |
| 6.2.2.5.4.1.5.7.2 | Check selection at first, late and empty sites with installed tariff keys | 6.2.2.5.4.1.5.7 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.1.6 | geom supplies Geometry for every compatible prefix | 6.2.2.5.4.1 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1.6.1 | den by normalization to 2048 | 6.2.2.5.4.1.6 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.6.2 | inj orders present sites by date, role and tie index | 6.2.2.5.4.1.6 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.3 | last identifies the most recent equal label at every charged head | 6.2.2.5.4.1.6 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.6.3.1 | Check tail precedes the head and no intervening equal label survives | 6.2.2.5.4.1.6.3 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4 | site gives RecordLocal or Seeded at every free site with an agreeing extension | 6.2.2.5.4.1.6 | 1 | astra-w17 | high | L |
| 6.2.2.5.4.1.6.4.1 | enough counts d exclusions in E | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.2 | live uses L≥q only at live dates with u·2^s>1024 | 6.2.2.5.4.1.6.4 | 4 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.3 | bill equals max(L−d,0)+A at each site | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.4 | pos gives nonnegative allowances on available tails | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.5 | allow sums the allowances within A | 6.2.2.5.4.1.6.4 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.6.4.6 | avoid excludes E uniformly over agreeing extensions | 6.2.2.5.4.1.6.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.6.4.6.1 | Check excluded labels remain determined when only prefix labels are fixed | 6.2.2.5.4.1.6.4.6 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.6.4.7 | transition bounds base by the fresh term or the latest available tail allowance | 6.2.2.5.4.1.6.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.6.4.7.1 | Check suppressed incoming edges, owners and exits for each site type | 6.2.2.5.4.1.6.4.7 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.7 | hit gives nonnegative p bounded by recorded charge plus base | 6.2.2.5.4.1 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.7.1 | Check the split for forced, extra, near-shared and guard requests | 6.2.2.5.4.1.7 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.8 | b0 and budget bound Model.total by cap | 6.2.2.5.4.1 | 3 | astra-w17 | med | M |
| 6.2.2.5.4.1.8.1 | Check nonnegative basic budgets for all free sites | 6.2.2.5.4.1.8 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.8.2 | Fanout.physical_bill bounds the site fee including transport | 6.2.2.5.4.1.8 | 6 | astra-w17 | low | S |
| 6.2.2.5.4.1.8.2.1 | Cert and Positive for installed tables by checking rates and prices | 6.2.2.5.4.1.8.2 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.2 | shape by length eight and first by the first date index | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | low | S |
| 6.2.2.5.4.1.8.2.3 | cert checks Certified on each installed table | 6.2.2.5.4.1.8.2 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.4 | date and guard from the site role, live by checking the active date | 6.2.2.5.4.1.8.2 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.5 | real and endpt from tape positions and terminal offsets | 6.2.2.5.4.1.8.2 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.8.2.5.1 | Check guard offset lies between 512 and 1537 | 6.2.2.5.4.1.8.2.5 | 3 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.6 | fee bounds firstFee by directFee | 6.2.2.5.4.1.8.2 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.8.2.6.1 | Compare installed first sharing and direct schedules | 6.2.2.5.4.1.8.2.6 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.1.8.2.7 | fit supplies enabled preceding lags and injective representing ports | 6.2.2.5.4.1.8.2 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.8.2.7.1 | Check port injection against every represented term including five-marker terms | 6.2.2.5.4.1.8.2.7 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.8.2.7.2 | Check donor bounds against each eligible column of v | 6.2.2.5.4.1.8.2.7 | 0 | astra-w17 | med | M |
| 6.2.2.5.4.1.8.3 | Pass from site and selection bounds to the full Model.total budget | 6.2.2.5.4.1.8 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.1.8.3.1 | Check the matching elimination hypotheses for the actual root and donor sets | 6.2.2.5.4.1.8.3 | 0 | astra-w17 | high | M |
| 6.2.2.5.4.1.9 | price gives common·cap ≤ cost | 6.2.2.5.4.1 | 1 | astra-w17 | med | M |
| 6.2.2.5.4.1.9.1 | Compare normalized matching, rank and guard factors on installed rows | 6.2.2.5.4.1.9 | 2 | astra-w17 | med | S |
| 6.2.2.5.4.2 | Bound cost by (u−1)^(q−initial) times guardCost times the string weights | 6.2.2.5.4 | 1 | astra-w17 | high | M |
| 6.2.2.5.4.2.1 | Check the handoff to product weights before summing initial choices and offsets | 6.2.2.5.4.2 | 0 | astra-w17 | high | M |
| 6.2.2.6 | first gives PhysicalDate for the once-scaled program at firstDate | 6.2.2 | 1 | astra-w17 | high | L |
| 6.2.2.6.1 | addr has zero change at entry and the correct flag and center count | 6.2.2.6 | 3 | astra-w17 | med | S |
| 6.2.2.6.2 | atB looks up block 10−b with b=firstDate | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.3 | nd by checking flag distinctness | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.4 | hf by flag membership | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.5 | fst by checking the first block indicator | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.6 | hc by center count ≤28 | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.7 | r0 by nonnegative rates on alternatives | 6.2.2.6 | 3 | astra-w17 | low | S |
| 6.2.2.6.8 | cap puts all alternative rates below H using the same scaling as 6.2.2.4 | 6.2.2.6 | 1 | astra-w17 | high | M |
| 6.2.2.6.8.1 | Check passage from the physical menu to the tuned first-date samples | 6.2.2.6.8 | 0 | astra-w17 | high | M |
| 6.2.2.6.9 | steps produces PhysicalStep for every ChangeSource | 6.2.2.6 | 1 | astra-w17 | med | M |
| 6.2.2.6.9.1 | stored checks mode and operator membership | 6.2.2.6.9 | 3 | astra-w17 | med | S |
| 6.2.2.6.9.2 | nn checks nonnegative transition weights | 6.2.2.6.9 | 3 | astra-w17 | low | S |
| 6.2.2.6.9.3 | cost bounds sidePair at every position by the corresponding PhysicalRow | 6.2.2.6.9 | 1 | astra-w17 | high | M |
| 6.2.2.6.9.3.1 | Compare marked and unmarked totals after summing all same-destination transitions | 6.2.2.6.9.3 | 0 | astra-w17 | high | M |
| 6.2.2.6.9.4 | link checks next change and shifted flag on nonzero transitions | 6.2.2.6.9 | 3 | astra-w17 | med | S |
| 6.2.2.6.10 | up bounds the scaled weight by scale times the alternative mixture | 6.2.2.6 | 1 | astra-w17 | high | M |
| 6.2.2.6.10.1 | Check the factor 257/256 occurs exactly once in the first mixture | 6.2.2.6.10 | 0 | astra-w17 | high | M |
| 6.2.2.6.11 | inactive uses dead when every outgoing weight vanishes | 6.2.2.6 | 3 | astra-w17 | med | S |
| 6.2.2.7 | other gives PhysicalDate for every different b<11 | 6.2.2 | 1 | astra-w17 | med | L |
| 6.2.2.7.1 | addr gives current change, flag and center count | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.7.2 | atB checks the reversed index for each ordinary block | 6.2.2.7 | 3 | astra-w17 | low | S |
| 6.2.2.7.3 | nd checks distinct flags | 6.2.2.7 | 3 | astra-w17 | low | S |
| 6.2.2.7.4 | hf checks stored flag membership | 6.2.2.7 | 3 | astra-w17 | low | S |
| 6.2.2.7.5 | ord checks the first indicator is false | 6.2.2.7 | 3 | astra-w17 | low | S |
| 6.2.2.7.6 | unique checks distinct alternative change keys | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.7.7 | src selects plain, local or carried ChangeSource | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.7.8 | plain at change zero uses the default operator and continuation | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.7.9 | step supplies PhysicalStep for this source | 6.2.2.7 | 1 | astra-w17 | med | M |
| 6.2.2.7.9.1 | stored checks default or local operator | 6.2.2.7.9 | 3 | astra-w17 | med | S |
| 6.2.2.7.9.2 | nn for ordinary weights by direct arithmetic | 6.2.2.7.9 | 3 | astra-w17 | low | S |
| 6.2.2.7.9.3 | cost bounds both components of the ordinary sidePair | 6.2.2.7.9 | 1 | astra-w17 | med | M |
| 6.2.2.7.9.3.1 | Check all mark and destination fibres including carried changes | 6.2.2.7.9.3 | 0 | astra-w17 | med | M |
| 6.2.2.7.9.4 | link preserves the correct next change and shifted flag | 6.2.2.7.9 | 3 | astra-w17 | med | S |
| 6.2.2.7.10 | up compares ordinary row weights with the scaled physical step | 6.2.2.7 | 1 | astra-w17 | med | S |
| 6.2.2.7.10.1 | Check scale and index for all nonzero weights | 6.2.2.7.10 | 2 | astra-w17 | med | S |
| 6.2.2.7.11 | inactive uses dead outside the ordinary support | 6.2.2.7 | 3 | astra-w17 | med | S |
| 6.2.2.8 | recur proves rounded value exists and covers ratValue | 6.2.2 | 3 | astra-w17 | med | M |
| 6.2.2.8.1 | Check all intermediate value options succeed for the selected cases | 6.2.2.8 | 3 | astra-w17 | med | S |
| 6.2.2.8.2 | Backward induction through plain, changed and mixed advances preserves upper rounding | 6.2.2.8 | 3 | astra-w17 | low | M |
| 6.2.2.9 | eval returns some (f k q c (previous k q c)) for the same case inputs | 6.2.2 | 3 | astra-w17 | med | M |
| 6.2.2.9.1 | Compute previous from the selected order without dropping tied dates | 6.2.2.9 | 3 | astra-w17 | low | S |
| 6.2.2.9.2 | Check roundedValue against the reference evaluator in every case | 6.2.2.9 | 3 | astra-w17 | med | S |
| 6.2.3 | price gives 257·exactSum f ≤ 572283269120 | 6.2 | 3 | astra-w17 | med | M |
| 6.2.3.1 | Sum cs75 to 2220768243 and multiply by 257 to check the budget | 6.2.3 | 3 | astra-w17 | low | S |
| 6.2.3.2 | Bound W·pairY / ((16·2^k)^q·2^200) by cs75 over 75 pairs | 6.2.3 | 3 | astra-w17 | med | M |
| 6.2.3.2.1 | q=4, width 16 check exactPair f 0 4 ≤ 2967 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.2 | q=4, width 32 check exactPair f 1 4 ≤ 125 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.3 | q=4, width 64 check exactPair f 2 4 ≤ 2 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.4 | q=5, width 16 check exactPair f 0 5 ≤ 51058 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.5 | q=5, width 32 check exactPair f 1 5 ≤ 2402 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.6 | q=5, width 64 check exactPair f 2 5 ≤ 22 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.7 | q=6, width 16 check exactPair f 0 6 ≤ 551535 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.8 | q=6, width 32 check exactPair f 1 6 ≤ 28989 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.9 | q=6, width 64 check exactPair f 2 6 ≤ 258 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.10 | q=7, width 16 check exactPair f 0 7 ≤ 3212286 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.11 | q=7, width 32 check exactPair f 1 7 ≤ 246342 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.12 | q=7, width 64 check exactPair f 2 7 ≤ 2170 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.13 | q=8, width 16 check exactPair f 0 8 ≤ 3897056 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.14 | q=8, width 32 check exactPair f 1 8 ≤ 1444635 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.15 | q=8, width 64 check exactPair f 2 8 ≤ 12729 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.16 | q=9, width 16 check exactPair f 0 9 ≤ 5064699 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.17 | q=9, width 32 check exactPair f 1 9 ≤ 3047211 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.18 | q=9, width 64 check exactPair f 2 9 ≤ 64359 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.19 | q=10, width 16 check exactPair f 0 10 ≤ 7022851 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.20 | q=10, width 32 check exactPair f 1 10 ≤ 2919533 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.21 | q=10, width 64 check exactPair f 2 10 ≤ 269060 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.22 | q=11, width 16 check exactPair f 0 11 ≤ 11768961 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.23 | q=11, width 32 check exactPair f 1 11 ≤ 2816488 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.24 | q=11, width 64 check exactPair f 2 11 ≤ 965926 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.25 | q=12, width 16 check exactPair f 0 12 ≤ 18612618 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.26 | q=12, width 32 check exactPair f 1 12 ≤ 5031196 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.27 | q=12, width 64 check exactPair f 2 12 ≤ 2612666 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.28 | q=13, width 16 check exactPair f 0 13 ≤ 28594227 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.29 | q=13, width 32 check exactPair f 1 13 ≤ 7917636 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.30 | q=13, width 64 check exactPair f 2 13 ≤ 3603951 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.31 | q=14, width 16 check exactPair f 0 14 ≤ 43254278 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.32 | q=14, width 32 check exactPair f 1 14 ≤ 10388030 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.33 | q=14, width 64 check exactPair f 2 14 ≤ 1872417 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.34 | q=15, width 16 check exactPair f 0 15 ≤ 60186537 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.35 | q=15, width 32 check exactPair f 1 15 ≤ 14482458 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.36 | q=15, width 64 check exactPair f 2 15 ≤ 798011 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.37 | q=16, width 16 check exactPair f 0 16 ≤ 84648084 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.38 | q=16, width 32 check exactPair f 1 16 ≤ 20427540 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.39 | q=16, width 64 check exactPair f 2 16 ≤ 521547 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.40 | q=17, width 16 check exactPair f 0 17 ≤ 105792250 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.41 | q=17, width 32 check exactPair f 1 17 ≤ 24797455 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.42 | q=17, width 64 check exactPair f 2 17 ≤ 790235 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.43 | q=18, width 16 check exactPair f 0 18 ≤ 125578544 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.44 | q=18, width 32 check exactPair f 1 18 ≤ 31502097 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.45 | q=18, width 64 check exactPair f 2 18 ≤ 826465 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.46 | q=19, width 16 check exactPair f 0 19 ≤ 145946976 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.47 | q=19, width 32 check exactPair f 1 19 ≤ 38805614 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.48 | q=19, width 64 check exactPair f 2 19 ≤ 1218044 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.49 | q=20, width 16 check exactPair f 0 20 ≤ 160592153 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.50 | q=20, width 32 check exactPair f 1 20 ≤ 45735612 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.51 | q=20, width 64 check exactPair f 2 20 ≤ 1532298 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.52 | q=21, width 16 check exactPair f 0 21 ≤ 169350537 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.53 | q=21, width 32 check exactPair f 1 21 ≤ 53248078 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.54 | q=21, width 64 check exactPair f 2 21 ≤ 1807124 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.55 | q=22, width 16 check exactPair f 0 22 ≤ 164986658 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.56 | q=22, width 32 check exactPair f 1 22 ≤ 57546385 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.57 | q=22, width 64 check exactPair f 2 22 ≤ 2052805 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.58 | q=23, width 16 check exactPair f 0 23 ≤ 119561937 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.59 | q=23, width 32 check exactPair f 1 23 ≤ 46661788 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.60 | q=23, width 64 check exactPair f 2 23 ≤ 1765689 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.61 | q=24, width 16 check exactPair f 0 24 ≤ 109612373 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.62 | q=24, width 32 check exactPair f 1 24 ≤ 47611078 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.63 | q=24, width 64 check exactPair f 2 24 ≤ 2010571 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.64 | q=25, width 16 check exactPair f 0 25 ≤ 87253211 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.65 | q=25, width 32 check exactPair f 1 25 ≤ 42314120 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.66 | q=25, width 64 check exactPair f 2 25 ≤ 1501595 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.67 | q=26, width 16 check exactPair f 0 26 ≤ 68062300 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.68 | q=26, width 32 check exactPair f 1 26 ≤ 36457016 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.69 | q=26, width 64 check exactPair f 2 26 ≤ 1276600 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.70 | q=27, width 16 check exactPair f 0 27 ≤ 59420111 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.71 | q=27, width 32 check exactPair f 1 27 ≤ 35299189 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.72 | q=27, width 64 check exactPair f 2 27 ≤ 1307753 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.73 | q=28, width 16 check exactPair f 0 28 ≤ 49507255 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.74 | q=28, width 32 check exactPair f 1 28 ≤ 31753215 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.3.2.75 | q=28, width 64 check exactPair f 2 28 ≤ 940252 | 6.2.3.2 | 2 | astra-w17 | med | S |
| 6.2.4 | Convert 4271/2 to the Bands premise by 2^20·4271/2=2239234048≤2530580843 | 6.2 | 3 | astra-w17 | low | S |
| 6.3 | late via Uniform2752LatePort.lateSum2752 gives lateSum ≤ 1144 | 6 | 6 | astra-w17 | low | S |
| 6.3.1 | lateBatched2752 via weightedLate gives Edge.late·10^6 ≤ batchedTargets.late | 6.3 | 6 | astra-w17 | low | S |
| 6.3.1.1 | lateDirect2752 uses Six.weighted to give pooled direct ≤ 723609753 | 6.3.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1 | lo2752 rewrites early directTicks then invokes lowTicks2752 at q=3 through 6 | 6.3.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.1 | q=3, width 16 via totalTrace3U16 gives pooled charge ≤ 78 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.2 | q=3, width 32 via totalTrace3U32 gives pooled charge ≤ 6 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.3 | q=3, width 64 via totalTrace3U64 gives pooled charge ≤ 1 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.4 | q=4, width 16 via totalRoll4U16 gives pooled charge ≤ 745299 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.5 | q=4, width 32 via totalSimple4U32 gives pooled charge ≤ 39544 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.6 | q=4, width 64 via totalSimple4U64 gives pooled charge ≤ 320 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.7 | q=5, width 16 via totalMiddle5U16 gives pooled charge ≤ 3870819 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.8 | q=5, width 32 via totalLeanOnly5U32 gives pooled charge ≤ 596996 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.9 | q=5, width 64 via totalLeanOnly5U64 gives pooled charge ≤ 8515 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.10 | q=6, width 16 via totalRollSix gives pooled charge ≤ 8189112 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.11 | q=6, width 32 via totalLeanOnly6U32 gives pooled charge ≤ 2774833 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.1.12 | q=6, width 64 via totalLeanOnly6U64 gives pooled charge ≤ 109062 | 6.3.1.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.2 | LateDirectChecked.verified via from_loads bounds acrossDates by directFee for q≥7 | 6.3.1.1 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.1 | tables_ok verifies the shared direct bank | 6.3.1.1.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2 | loads supplies all direct Load certificates by width and load | 6.3.1.1.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.1 | N7.load16 verifies direct Load at q=7, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.2 | N7.load32 verifies direct Load at q=7, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.3 | N7.load64 verifies direct Load at q=7, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.4 | N8.load16 verifies direct Load at q=8, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.5 | N8.load32 verifies direct Load at q=8, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.6 | N8.load64 verifies direct Load at q=8, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.7 | N9.load16 verifies direct Load at q=9, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.8 | N9.load32 verifies direct Load at q=9, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.9 | N9.load64 verifies direct Load at q=9, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.10 | N10.load16 verifies direct Load at q=10, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.11 | N10.load32 verifies direct Load at q=10, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.12 | N10.load64 verifies direct Load at q=10, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.13 | N11.load16 verifies direct Load at q=11, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.14 | N11.load32 verifies direct Load at q=11, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.15 | N11.load64 verifies direct Load at q=11, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.16 | N12.load16 verifies direct Load at q=12, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.17 | N12.load32 verifies direct Load at q=12, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.18 | N12.load64 verifies direct Load at q=12, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.19 | N13.load16 verifies direct Load at q=13, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.20 | N13.load32 verifies direct Load at q=13, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.21 | N13.load64 verifies direct Load at q=13, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.22 | N14.load16 verifies direct Load at q=14, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.23 | N14.load32 verifies direct Load at q=14, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.24 | N14.load64 verifies direct Load at q=14, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.25 | N15.load16 verifies direct Load at q=15, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.26 | N15.load32 verifies direct Load at q=15, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.27 | N15.load64 verifies direct Load at q=15, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.28 | N16.load16 verifies direct Load at q=16, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.29 | N16.load32 verifies direct Load at q=16, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.30 | N16.load64 verifies direct Load at q=16, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.31 | N17.load16 verifies direct Load at q=17, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.32 | N17.load32 verifies direct Load at q=17, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.33 | N17.load64 verifies direct Load at q=17, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.34 | N18.load16 verifies direct Load at q=18, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.35 | N18.load32 verifies direct Load at q=18, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.36 | N18.load64 verifies direct Load at q=18, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.37 | N19.load16 verifies direct Load at q=19, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.38 | N19.load32 verifies direct Load at q=19, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.39 | N19.load64 verifies direct Load at q=19, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.40 | N20.load16 verifies direct Load at q=20, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.41 | N20.load32 verifies direct Load at q=20, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.42 | N20.load64 verifies direct Load at q=20, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.43 | N21.load16 verifies direct Load at q=21, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.44 | N21.load32 verifies direct Load at q=21, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.45 | N21.load64 verifies direct Load at q=21, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.46 | N22.load16 verifies direct Load at q=22, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.47 | N22.load32 verifies direct Load at q=22, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.48 | N22.load64 verifies direct Load at q=22, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.49 | N23.load16 verifies direct Load at q=23, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.50 | N23.load32 verifies direct Load at q=23, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.51 | N23.load64 verifies direct Load at q=23, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.52 | N24.load16 verifies direct Load at q=24, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.53 | N24.load32 verifies direct Load at q=24, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.54 | N24.load64 verifies direct Load at q=24, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.55 | N25.load16 verifies direct Load at q=25, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.56 | N25.load32 verifies direct Load at q=25, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.57 | N25.load64 verifies direct Load at q=25, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.58 | N26.load16 verifies direct Load at q=26, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.59 | N26.load32 verifies direct Load at q=26, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.60 | N26.load64 verifies direct Load at q=26, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.61 | N27.load16 verifies direct Load at q=27, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.62 | N27.load32 verifies direct Load at q=27, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.63 | N27.load64 verifies direct Load at q=27, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.64 | N28.load16 verifies direct Load at q=28, width 16 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.65 | N28.load32 verifies direct Load at q=28, width 32 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.1.2.2.66 | N28.load64 verifies direct Load at q=28, width 64 | 6.3.1.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2 | weightedIncompleteClosed gives pooled incomplete ≤ 384789314 | 6.3.1 | 6 | astra-w17 | low | S |
| 6.3.1.2.1 | weightedIncomplete_of_series reduces the last rows by terminal_all and series_start | 6.3.1.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2 | SeriesChecks.ofRows supplies series at every width, q=7 through 28 and c<2 | 6.3.1.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.1 | Fast.words_of_matrices uses lateMatrices | 6.3.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2 | Fast.allRows dispatches the installed RowChecks | 6.3.1.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.1 | rowsN7U16C0 gives RowChecks words 7 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.2 | rowsN7U16C1 gives RowChecks words 7 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.3 | rowsN7U32C0 gives RowChecks words 7 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.4 | rowsN7U32C1 gives RowChecks words 7 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.5 | rowsN7U64C0 gives RowChecks words 7 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.6 | rowsN7U64C1 gives RowChecks words 7 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.7 | rowsN8U16C0 gives RowChecks words 8 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.8 | rowsN8U16C1 gives RowChecks words 8 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.9 | rowsN8U32C0 gives RowChecks words 8 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.10 | rowsN8U32C1 gives RowChecks words 8 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.11 | rowsN8U64C0 gives RowChecks words 8 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.12 | rowsN8U64C1 gives RowChecks words 8 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.13 | rowsN9U16C0 gives RowChecks words 9 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.14 | rowsN9U16C1 gives RowChecks words 9 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.15 | rowsN9U32C0 gives RowChecks words 9 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.16 | rowsN9U32C1 gives RowChecks words 9 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.17 | rowsN9U64C0 gives RowChecks words 9 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.18 | rowsN9U64C1 gives RowChecks words 9 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.19 | rowsN10U16C0 gives RowChecks words 10 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.20 | rowsN10U16C1 gives RowChecks words 10 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.21 | rowsN10U32C0 gives RowChecks words 10 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.22 | rowsN10U32C1 gives RowChecks words 10 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.23 | rowsN10U64C0 gives RowChecks words 10 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.24 | rowsN10U64C1 gives RowChecks words 10 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.25 | rowsN11U16C0 gives RowChecks words 11 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.26 | rowsN11U16C1 gives RowChecks words 11 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.27 | rowsN11U32C0 gives RowChecks words 11 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.28 | rowsN11U32C1 gives RowChecks words 11 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.29 | rowsN11U64C0 gives RowChecks words 11 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.30 | rowsN11U64C1 gives RowChecks words 11 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.31 | rowsN12U16C0 gives RowChecks words 12 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.32 | rowsN12U16C1 gives RowChecks words 12 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.33 | rowsN12U32C0 gives RowChecks words 12 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.34 | rowsN12U32C1 gives RowChecks words 12 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.35 | rowsN12U64C0 gives RowChecks words 12 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.36 | rowsN12U64C1 gives RowChecks words 12 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.37 | rowsN13U16C0 gives RowChecks words 13 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.38 | rowsN13U16C1 gives RowChecks words 13 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.39 | rowsN13U32C0 gives RowChecks words 13 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.40 | rowsN13U32C1 gives RowChecks words 13 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.41 | rowsN13U64C0 gives RowChecks words 13 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.42 | rowsN13U64C1 gives RowChecks words 13 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.43 | rowsN14U16C0 gives RowChecks words 14 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.44 | rowsN14U16C1 gives RowChecks words 14 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.45 | rowsN14U32C0 gives RowChecks words 14 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.46 | rowsN14U32C1 gives RowChecks words 14 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.47 | rowsN14U64C0 gives RowChecks words 14 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.48 | rowsN14U64C1 gives RowChecks words 14 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.49 | rowsN15U16C0 gives RowChecks words 15 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.50 | rowsN15U16C1 gives RowChecks words 15 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.51 | rowsN15U32C0 gives RowChecks words 15 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.52 | rowsN15U32C1 gives RowChecks words 15 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.53 | rowsN15U64C0 gives RowChecks words 15 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.54 | rowsN15U64C1 gives RowChecks words 15 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.55 | rowsN16U16C0 gives RowChecks words 16 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.56 | rowsN16U16C1 gives RowChecks words 16 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.57 | rowsN16U32C0 gives RowChecks words 16 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.58 | rowsN16U32C1 gives RowChecks words 16 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.59 | rowsN16U64C0 gives RowChecks words 16 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.60 | rowsN16U64C1 gives RowChecks words 16 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.61 | rowsN17U16C0 gives RowChecks words 17 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.62 | rowsN17U16C1 gives RowChecks words 17 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.63 | rowsN17U32C0 gives RowChecks words 17 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.64 | rowsN17U32C1 gives RowChecks words 17 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.65 | rowsN17U64C0 gives RowChecks words 17 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.66 | rowsN17U64C1 gives RowChecks words 17 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.67 | rowsN18U16C0 gives RowChecks words 18 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.68 | rowsN18U16C1 gives RowChecks words 18 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.69 | rowsN18U32C0 gives RowChecks words 18 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.70 | rowsN18U32C1 gives RowChecks words 18 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.71 | rowsN18U64C0 gives RowChecks words 18 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.72 | rowsN18U64C1 gives RowChecks words 18 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.73 | rowsN19U16C0 gives RowChecks words 19 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.74 | rowsN19U16C1 gives RowChecks words 19 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.75 | rowsN19U32C0 gives RowChecks words 19 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.76 | rowsN19U32C1 gives RowChecks words 19 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.77 | rowsN19U64C0 gives RowChecks words 19 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.78 | rowsN19U64C1 gives RowChecks words 19 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.79 | rowsN20U16C0 gives RowChecks words 20 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.80 | rowsN20U16C1 gives RowChecks words 20 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.81 | rowsN20U32C0 gives RowChecks words 20 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.82 | rowsN20U32C1 gives RowChecks words 20 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.83 | rowsN20U64C0 gives RowChecks words 20 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.84 | rowsN20U64C1 gives RowChecks words 20 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.85 | rowsN21U16C0 gives RowChecks words 21 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.86 | rowsN21U16C1 gives RowChecks words 21 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.87 | rowsN21U32C0 gives RowChecks words 21 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.88 | rowsN21U32C1 gives RowChecks words 21 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.89 | rowsN21U64C0 gives RowChecks words 21 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.90 | rowsN21U64C1 gives RowChecks words 21 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.91 | rowsN22U16C0 gives RowChecks words 22 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.92 | rowsN22U16C1 gives RowChecks words 22 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.93 | rowsN22U32C0 gives RowChecks words 22 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.94 | rowsN22U32C1 gives RowChecks words 22 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.95 | rowsN22U64C0 gives RowChecks words 22 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.96 | rowsN22U64C1 gives RowChecks words 22 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.97 | rowsN23U16C0 gives RowChecks words 23 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.98 | rowsN23U16C1 gives RowChecks words 23 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.99 | rowsN23U32C0 gives RowChecks words 23 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.100 | rowsN23U32C1 gives RowChecks words 23 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.101 | rowsN23U64C0 gives RowChecks words 23 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.102 | rowsN23U64C1 gives RowChecks words 23 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.103 | rowsN24U16C0 gives RowChecks words 24 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.104 | rowsN24U16C1 gives RowChecks words 24 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.105 | rowsN24U32C0 gives RowChecks words 24 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.106 | rowsN24U32C1 gives RowChecks words 24 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.107 | rowsN24U64C0 gives RowChecks words 24 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.108 | rowsN24U64C1 gives RowChecks words 24 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.109 | rowsN25U16C0 gives RowChecks words 25 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.110 | rowsN25U16C1 gives RowChecks words 25 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.111 | rowsN25U32C0 gives RowChecks words 25 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.112 | rowsN25U32C1 gives RowChecks words 25 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.113 | rowsN25U64C0 gives RowChecks words 25 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.114 | rowsN25U64C1 gives RowChecks words 25 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.115 | rowsN26U16C0 gives RowChecks words 26 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.116 | rowsN26U16C1 gives RowChecks words 26 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.117 | rowsN26U32C0 gives RowChecks words 26 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.118 | rowsN26U32C1 gives RowChecks words 26 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.119 | rowsN26U64C0 gives RowChecks words 26 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.120 | rowsN26U64C1 gives RowChecks words 26 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.121 | rowsN27U16C0 gives RowChecks words 27 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.122 | rowsN27U16C1 gives RowChecks words 27 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.123 | rowsN27U32C0 gives RowChecks words 27 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.124 | rowsN27U32C1 gives RowChecks words 27 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.125 | rowsN27U64C0 gives RowChecks words 27 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.126 | rowsN27U64C1 gives RowChecks words 27 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.127 | rowsN28U16C0 gives RowChecks words 28 16 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.128 | rowsN28U16C1 gives RowChecks words 28 16 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.129 | rowsN28U32C0 gives RowChecks words 28 32 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.130 | rowsN28U32C1 gives RowChecks words 28 32 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.131 | rowsN28U64C0 gives RowChecks words 28 64 0 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.1.2.2.2.132 | rowsN28U64C1 gives RowChecks words 28 64 1 | 6.3.1.2.2.2 | 6 | astra-w17 | low | S |
| 6.3.2 | batched_late_le_cap checks 1199570944/2^20 ≤ 1144 | 6.3 | 6 | astra-w17 | low | S |
| 6.3.3 | lateSum and Edge.late·10^6 coincide by definition on the Bands input | 6.3 | 6 | astra-w17 | low | S |
| 6.4 | LowBalance2752.images2752_low_bill_of_bands applies hM1_of_balance | 6 | 6 | astra-w17 | low | S |
| 6.4.1 | Ledger scale 5713/4002 by reflexivity | 6.4 | 6 | astra-w17 | low | S |
| 6.4.2 | Tick denominator 2^20 is positive | 6.4 | 6 | astra-w17 | low | S |
| 6.4.3 | Check 1136 + 2530580843/2^20 + 1144 ≤ 4711.5 | 6.4 | 6 | astra-w17 | low | S |
| 6.8 | Section 6 contribution to source, time and memory gates | 6 | 1 | astra-w17 | high | M |
| 6.8.1 | Closure contribution fits the 32 MiB root limit | 6.8 | 1 | astra-w17 | high | M |
| 6.8.1.1 | Measure retained closure against the 1 MB working allocation after import pruning | 6.8.1 | 0 | astra-w17 | high | M |
| 6.8.1.2 | Measure interior source and tables after deduplicating shared dependencies | 6.8.1 | 0 | astra-w17 | high | M |
| 6.8.1.3 | Measure late and fold closure not already counted | 6.8.1 | 0 | astra-w17 | med | S |
| 6.8.2 | Total kernel contribution fits the 10 h root limit | 6.8 | 1 | astra-w17 | high | L |
| 6.8.2.1 | Reduce retained computation to about 30 minutes or less and measure all 95 cells | 6.8.2 | 0 | astra-w17 | high | L |
| 6.8.2.2 | Measure all interior load and matrix shards including shared checks | 6.8.2 | 0 | astra-w17 | high | L |
| 6.8.2.3 | Measure incremental late and fold time | 6.8.2 | 0 | astra-w17 | med | S |
| 6.8.3 | Every module stays within 24 GiB | 6.8 | 1 | astra-w17 | med | M |
| 6.8.3.1 | Record peak retained shard memory for all loads | 6.8.3 | 0 | astra-w17 | med | S |
| 6.8.3.2 | Record peak interior shard memory for all case groups | 6.8.3 | 0 | astra-w17 | med | S |
| 6.8.3.3 | Verify late and fold module peaks on the final closure | 6.8.3 | 0 | astra-w17 | low | S |

## 7. Image and signer

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 7 | Install the capped signer image and connect the machine witnesses | 1.5 | 1 | w2 | high | L |
| 7.1 | T — prove the target image equality | 7 | 1 | w2 | med | M |
| 7.1.1 | Match the signer to SignerLog.sub | 7.1 | 0 | w2 | med | M |
| 7.1.2 | Preserve the keygen and verifier components | 7.1 | 0 | w2 | med | M |
| 7.2 | A5 — bound the joint signing failure off the cap loss | 7 | 1 | w2 | med | M |
| 7.2.1 | Use the fixed capPlan on every key | 7.2 | 0 | w2 | med | M |
| 7.2.2 | Pay the retained retries and the final tail | 7.2 | 0 | w2 | med | M |
| 7.3 | Actual signer paths | 7 | 1 | w2 | med | M |
| 7.3.1 | Prove the owner return and shared history claims | 7.3 | 0 | w2 | med | M |
| 7.3.2 | Supply the successful signing call floor | 7.3 | 0 | w2 | med | M |

## 8. Payment and ring read

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 8 | Supply R9a payment and the physical ring read | 1.1 | 1 | w12 | high | L |
| 8.1 | Physical visits | 8 | 1 | w12 | med | M |
| 8.1.1 | Trace the retained signing visit | 8.1 | 0 | w12 | med | M |
| 8.1.2 | Bound every paid query in the call budget | 8.1 | 0 | w12 | med | M |
| 8.2 | Last writer | 8 | 1 | w12 | med | M |
| 8.2.1 | Identify the read buffer at the active state | 8.2 | 0 | w12 | med | M |
| 8.2.2 | Show the indexed writer supplies the same value | 8.2 | 0 | w12 | med | M |
| 8.3 | Ring read | 8 | 1 | w12 | med | M |
| 8.3.1 | Match the installed query and output | 8.3 | 0 | w12 | med | M |
| 8.3.2 | Transport the saved record to the gate lookup | 8.3 | 0 | w12 | med | M |

## 9. Comparisons between trials

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 9 | Justify the coupled upper service and its comparisons across trials | 1.1 | 1 | astra-w23 | high | L |
| 9.1 | Cross-secret upper gate at fixed usable exterior | 9 | 1 | astra-w23 | high | M |
| 9.1.1 | Fix one usable exterior ω and a single Deep record Δω ω before choosing either key half | 9.1 | 1 | astra-w23 | high | M |
| 9.1.1.1 | Fix the exterior data determining the common rule without projecting a key | 9.1.1 | 0 | astra-w23 | high | M |
| 9.1.1.2 | Show the usable subtype supplies all exterior side conditions simultaneously | 9.1.1 | 0 | astra-w23 | high | M |
| 9.1.2 | Separate the key-dependent sk, T, T₀ and Inst from the common Deep record | 9.1 | 1 | astra-w23 | high | M |
| 9.1.2.1 | Supply hk by setting sk to key a s on the left | 9.1.2 | 0 | astra-w23 | med | M |
| 9.1.2.2 | Supply hk independently at the right pair | 9.1.2 | 0 | astra-w23 | med | M |
| 9.1.2.3 | Allow hI to use Gen for the corresponding sk only | 9.1.2 | 0 | astra-w23 | med | M |
| 9.1.2.4 | Check hT outside Inst separately for each table | 9.1.2 | 0 | astra-w23 | med | M |
| 9.1.3 | Prove hΔ by record equality on all arguments, including histories on Gen events | 9.1 | 1 | astra-w23 | high | M |
| 9.1.3.1 | Identify Deep.siteOK with the exterior field for every row and site | 9.1.3 | 0 | astra-w23 | med | M |
| 9.1.3.2 | Identify Deep.avail with the exterior field for every history and location | 9.1.3 | 0 | astra-w23 | med | M |
| 9.1.3.3 | Identify Deep.U with the exterior field for every location | 9.1.3 | 0 | astra-w23 | med | M |
| 9.1.3.4 | Identify Deep.D with the exterior field for every location and label | 9.1.3 | 0 | astra-w23 | med | M |
| 9.1.3.5 | Identify Deep.bg with the exterior field for every query | 9.1.3 | 0 | astra-w23 | med | M |
| 9.1.3.6 | Identify Deep.other with the exterior field for every history, query and view via 9.2.2 | 9.1.3 | 0 | astra-w23 | high | M |
| 9.1.3.7 | Identify Deep.grant with the exterior field for every history, message and coordinate | 9.1.3 | 0 | astra-w23 | high | M |
| 9.1.3.8 | Identify Deep.sign with the exterior field for every history, message and view | 9.1.3 | 0 | astra-w23 | high | M |
| 9.2 | Cross-key comparison at the same public observation | 9 | 1 | astra-w23 | high | M |
| 9.2.1 | Compare the two Builder outputs on the required projection | 9.2 | 0 | astra-w22 | high | M |
| 9.2.2 | Identify gateOther extensionally at every history, query and view, even off the execution path | 9.2 | 1 | astra-w23 | high | M |
| 9.2.2.1 | Compare the default answer some (bg q) at gateAt = none | 9.2.2 | 0 | astra-w23 | high | M |
| 9.2.2.2 | Compare both ring family answers at one query across the grid | 9.2.2 | 0 | astra-w23 | high | M |
| 9.2.2.3 | Compare both middle family answers at one query across the grid | 9.2.2 | 0 | astra-w23 | high | M |
| 9.2.2.4 | Compare both recurrence family answers at one query across the grid | 9.2.2 | 0 | astra-w23 | high | M |
| 9.2.2.5 | Compare both upper answers at one query across the grid | 9.2.2 | 1 | astra-w23 | high | M |
| 9.2.2.5.1 | On a chain with uavail false the answer is none by direct reduction of UData.ans in both records under the stated tests | 9.2.2.5 | 2 | astra-w23 | low | S |
| 9.2.2.5.2 | On an available nonphysical chain the answer is none by direct reduction of UData.ans in both records under the stated tests | 9.2.2.5 | 2 | astra-w23 | low | S |
| 9.2.2.5.3 | On an available physical chain compare some (W q) | 9.2.2.5 | 0 | astra-w23 | high | M |
| 9.2.2.5.4 | On a nonchain with fixedP false the answer is none by direct reduction of UData.ans in both records under the stated tests | 9.2.2.5 | 2 | astra-w23 | low | S |
| 9.2.2.5.5 | On a nonchain with fixedP true compare some (W q) | 9.2.2.5 | 0 | astra-w23 | high | M |
| 9.2.2.5.6 | Check the chain, availability and prescription tests agree or give the same result | 9.2.2.5 | 0 | astra-w23 | high | M |
| 9.2.2.6 | Check the dispatch agrees or prove equal answers directly if branches differ | 9.2.2 | 0 | astra-w23 | high | M |
| 9.2.3 | Compare the prescribed upper words at the same query across the two installed tables | 9.2 | 1 | astra-w23 | high | M |
| 9.2.3.1 | Establish hU on the left at cell membership and Presc | 9.2.3 | 0 | astra-w23 | high | M |
| 9.2.3.2 | Establish hU on the right at cell membership and Presc | 9.2.3 | 0 | astra-w23 | high | M |
| 9.2.3.3 | Relate installed replies to a common exterior word on these cells only | 9.2.3 | 0 | astra-w23 | high | M |
| 9.3 | Cross-message comparison | 9 | 1 | astra-w23 | high | M |
| 9.3.1 | Identify the common prefix before the changed message is read | 9.3 | 0 | astra-w23 | high | M |
| 9.3.2 | Check that the upper exposure used by the payment survives the change | 9.3 | 0 | astra-w23 | high | M |
| 9.4 | Cross-digest comparison | 9 | 1 | astra-w23 | high | M |
| 9.4.1 | Name the digest-dependent cells | 9.4 | 0 | astra-w23 | high | M |
| 9.4.2 | Compare the projected result on the unexposed cells | 9.4 | 0 | astra-w23 | high | M |
| 9.4.3 | Charge a change on an exposed cell to the specified event | 9.4 | 0 | astra-w23 | high | M |
| 9.5 | Cross-trial menu probe | 9 | 1 | astra-w21 | high | M |
| 9.5.1 | Fix every other coordinate before changing one selected zero | 9.5 | 0 | astra-w21 | high | M |
| 9.5.2 | Preserve only the partial probe needed by eM | 9.5 | 5 | astra-w21 | high | M |
| 9.5.2.1 | Check the compiled partial-probe theorem at the actual menu | 9.5.2 | 0 | astra-w21 | med | M |
| 9.5.2.2 | Transport the probe equality through the installed fee integrand | 9.5.2 | 0 | astra-w21 | med | M |
| 9.5.3 | Check that the numerical readerGamma is unchanged | 9.5 | 0 | astra-w21 | high | M |
| 9.6 | Physical upper gate in one trial | 9 | 1 | astra-w23 | med | M |
| 9.6.1 | Choose UData.cells, the finite upper family | 9.6 | 0 | astra-w23 | med | M |
| 9.6.2 | Identify the chain predicate | 9.6 | 0 | astra-w23 | med | M |
| 9.6.3 | Identify fixedP for a nonchain cell | 9.6 | 0 | astra-w23 | med | M |
| 9.6.4 | Specify the physical predicate on chains | 9.6 | 0 | astra-w23 | med | M |
| 9.6.5 | Read the installed word W | 9.6 | 0 | astra-w23 | med | M |
| 9.6.6 | Identify the history test uavail | 9.6 | 0 | astra-w23 | med | M |
| 9.6.7 | Define the live operand liveOp | 9.6 | 0 | astra-w23 | med | M |
| 9.6.8 | Identify the matching label liveLab | 9.6 | 0 | astra-w23 | med | M |
| 9.7 | Join the two-trial comparisons with the gate record | 9 | 1 | astra-w23 | med | M |
| 9.7.1 | Verify PhysLive on physical chains | 9.7 | 0 | astra-w23 | med | M |
| 9.7.2 | Prove UpShape for every upper query | 9.7 | 0 | astra-w23 | med | M |
| 9.7.3 | Identify prescribed upper words with T₀ | 9.7 | 0 | astra-w23 | med | M |
| 9.7.4 | Instantiate coupled_grid with the common Δ and the actual sk for each usable grid pair | 9.7 | 1 | astra-w23 | med | M |
| 9.7.4.1 | Use hΔ at the exact usable subtype in the population theorem | 9.7.4 | 0 | astra-w23 | med | M |
| 9.7.4.2 | Use hk at that same pair without a Gen side condition | 9.7.4 | 0 | astra-w23 | med | M |

## 10. Source size

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 10 | Make the final merged source closure strictly smaller than 33,554,432 bytes | 0 | 1 | astra-w23 | low | L |
| 10.1 | Identify the contest closure | 10 | 1 | astra-w23 | med | M |
| 10.1.1 | Freeze the submitted root and complete import map | 10.1 | 0 | astra-w23 | med | M |
| 10.1.2 | Include all private dependencies and generated Lean under their deployed names | 10.1 | 0 | astra-w23 | med | M |
| 10.1.3 | Exclude comparison-only probes and check no excluded original shadows a replacement | 10.1 | 0 | astra-w23 | med | M |
| 10.2 | Reproduce the raw source count | 10 | 2 | astra-w23 | med | M |
| 10.2.1 | Count every reachable local module once in bytes | 10.2 | 0 | astra-w23 | med | M |
| 10.2.2 | Charge changed import lengths and shared decoders once | 10.2 | 0 | astra-w23 | med | M |
| 10.2.3 | Compare against the contest size rule on the final tree | 10.2 | 0 | astra-w23 | med | M |
| 10.3 | Reduce the dependency graph | 10 | 1 | astra-w23 | med | M |
| 10.3.1 | Apply the two-root import changes only after validation | 10.3 | 5 | astra-w23 | med | M |
| 10.3.1.1 | Verify the committed direct imports on the chosen roots | 10.3.1 | 0 | astra-w23 | low | S |
| 10.3.2 | Remove the unused aligned pages through scalar store assembly | 10.3 | 5 | astra-w23 | med | M |
| 10.3.2.1 | Check the three formulas at empty aligned set in quotes_empty | 10.3.2 | 0 | astra-w23 | low | S |
| 10.3.3 | Recalculate overlap with earlier source savings | 10.3 | 0 | astra-w23 | med | M |
| 10.4 | Reduce numerical source | 10 | 1 | astra-w23 | med | M |
| 10.4.1 | Validate the F2, scale and shared bank replacements | 10.4 | 5 | astra-w23 | med | M |
| 10.4.1.1 | Compare the generated bank outputs with all original statements | 10.4.1 | 0 | astra-w23 | low | S |
| 10.4.2 | Validate low width and high sheet replacements | 10.4 | 5 | astra-w23 | med | M |
| 10.4.2.1 | Emit all width replacements and verify the redirects | 10.4.2 | 0 | astra-w23 | low | S |
| 10.4.3 | Validate the retained ledger and grid representations | 10.4 | 5 | astra-w23 | med | M |
| 10.4.3.1 | Certify equality of the reconstructed lists on every index | 10.4.3 | 0 | astra-w23 | low | S |
| 10.4.4 | Validate the remaining private literal pilots | 10.4 | 5 | astra-w23 | med | M |
| 10.4.4.1 | Record each pending kernel result and withdraw failed variants | 10.4.4 | 0 | astra-w23 | low | S |
| 10.4.5 | Reduce tracked source by the remaining measured deficit | 10.4 | 0 | astra-w23 | med | M |
| 10.5 | Certify the final size | 10 | 1 | astra-w23 | med | M |
| 10.5.1 | Regenerate the manifest from a clean checkout | 10.5 | 0 | astra-w23 | med | M |
| 10.5.2 | Compare hashes of generated sources | 10.5 | 0 | astra-w23 | med | M |
| 10.5.3 | Run the official source-size measurement on the submission | 10.5 | 0 | astra-w23 | med | M |

## 11. Checking time

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 11 | Check the complete contest closure in under ten hours | 0 | 1 | astra-w23 | low | L |
| 11.1 | Establish the baseline | 11 | 2 | astra-w23 | med | M |
| 11.1.1 | Identify the measured modules and distinguish stopped jobs | 11.1 | 0 | astra-w23 | med | M |
| 11.1.2 | Separate time in reused dependencies from time in the submitted closure | 11.1 | 0 | astra-w23 | med | M |
| 11.1.3 | Confirm the official timing convention | 11.1 | 0 | astra-w23 | med | M |
| 11.2 | Reduce Product cost | 11 | 1 | astra-w23 | med | M |
| 11.2.1 | Fold the scalar selector before maximizing | 11.2 | 5 | astra-w23 | med | M |
| 11.2.1.1 | Check survivorTotals lookup at i+j | 11.2.1 | 0 | astra-w23 | low | S |
| 11.2.1.2 | Validate selected_exactRad_le on the new common selector | 11.2.1 | 0 | astra-w23 | low | S |
| 11.2.2 | Batch the fast step lane comparisons | 11.2 | 3 | astra-w23 | med | M |
| 11.2.2.1 | Prove the 143-bit guard precludes carries | 11.2.2 | 0 | astra-w23 | low | S |
| 11.2.2.2 | Derive all 48 per-lane inequalities | 11.2.2 | 0 | astra-w23 | low | S |
| 11.2.3 | Replace the monotonicity scan by an adjacent-word comparison | 11.2 | 3 | astra-w23 | med | M |
| 11.2.3.1 | Prove the shifted word test implies adjacent comparisons | 11.2.3 | 0 | astra-w23 | low | S |
| 11.2.4 | Check repeated endpoint padding | 11.2 | 3 | astra-w23 | med | M |
| 11.2.4.1 | Transport equality at both endpoints through weak monotonicity | 11.2.4 | 0 | astra-w23 | low | S |
| 11.2.5 | Reduce contract and guard work on the remaining hot cells | 11.2 | 0 | astra-w23 | med | M |
| 11.3 | Reduce the rest of the graph | 11 | 1 | astra-w23 | med | M |
| 11.3.1 | Remove the timed ChainBins dependencies | 11.3 | 5 | astra-w23 | med | M |
| 11.3.1.1 | Confirm the 110 measured names are absent after full integration | 11.3.1 | 0 | astra-w23 | low | S |
| 11.3.2 | Budget the other heavy and retained computations | 11.3 | 0 | astra-w23 | med | M |
| 11.3.3 | Reconcile the runtime cost of source regeneration | 11.3 | 0 | astra-w23 | med | M |
| 11.4 | Check the whole submission | 11 | 1 | astra-w23 | med | M |
| 11.4.1 | Confirm the same target and toolchain as the final size run | 11.4 | 0 | astra-w23 | med | M |
| 11.4.2 | Measure the official clean run to completion | 11.4 | 0 | astra-w23 | med | M |
| 11.4.3 | Compare elapsed time with 36,000 seconds | 11.4 | 0 | astra-w23 | med | M |

## 12. Peak memory

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 12 | Keep every checked module within the 24 GiB limit | 0 | 1 | astra-w23 | low | L |
| 12.1 | Measure the baseline | 12 | 2 | astra-w23 | med | M |
| 12.1.1 | Review capsplit3 failures separately from completed modules | 12.1 | 0 | astra-w23 | med | M |
| 12.1.2 | Identify the largest successful modules | 12.1 | 0 | astra-w23 | med | M |
| 12.1.3 | Separate the local queue cap from the contest limit | 12.1 | 0 | astra-w23 | med | M |
| 12.2 | Reduce the peak | 12 | 1 | astra-w23 | med | M |
| 12.2.1 | Split the C and E scalar continuations | 12.2 | 5 | astra-w23 | med | M |
| 12.2.1.1 | Measure q=26 and q=27 at width 16 separately | 12.2.1 | 0 | astra-w23 | low | S |
| 12.2.2 | Check each block slice against its unchanged interval | 12.2 | 5 | astra-w23 | med | M |
| 12.2.2.1 | Join the five half-open ranges and recheck the block statement | 12.2.2 | 0 | astra-w23 | low | S |
| 12.2.3 | Recheck A through E under the queue memory cap | 12.2 | 0 | astra-w23 | med | M |
| 12.2.4 | Reduce any remaining failing cell, plane or guard peak | 12.2 | 0 | astra-w23 | med | M |
| 12.3 | Check the whole submission | 12 | 1 | astra-w23 | med | M |
| 12.3.1 | Record each module peak under the official checker | 12.3 | 0 | astra-w23 | med | M |
| 12.3.2 | Check every exit status and detect truncated runs | 12.3 | 0 | astra-w23 | med | M |
| 12.3.3 | Compare the maximum against 24 × 2^30 bytes | 12.3 | 0 | astra-w23 | med | M |
