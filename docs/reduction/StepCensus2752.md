# Proof steps for security at 2,752 bytes

**471 steps** on the route from the fixed image to an unconditional security theorem and the three resource checks.

| Stage | Evidence | Steps |
|---|---|---:|
| 0 | Unresolved stub | 329 |
| 1 | Approach known | 72 |
| 2 | Estimate or numbers checked | 3 |
| 3 | Paper written | 10 |
| 4 | Paper audited | 11 |
| 5 | Lean written | 26 |
| 6 | Lean validated on main | 20 |

| Risk of restatement | Steps |
|---|---:|
| low | 68 |
| med | 339 |
| high | 64 |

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

* Section 3 uses astra-w20 `HeavyStepCensus2752.md` at `cea859d52a3af954138e072429adc45b31af0c5e`.

## 0. Scope

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 0 | Accept one fixed 2,752-byte image and its closed security proof under all three resource limits | — | 1 | astra-w23 | high | L |

## 1. Security and its inputs

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 1 | Supply Alias29.U2752.images2752_security with no remaining named inputs | 0 | 1 | astra-w23 | high | L |
| 1.1 | R — construct Reader2752 a Q uniformly for every admissible adversary and budget | 1 | 1 | astra-w23 | high | L |
| 1.2 | hM1 — 10⁶ (5713/4002) tableCost repairRate ≤ 10375 | 1 | 5 | astra-w23 | med | L |
| 1.3 | hH1 — 10⁶ largeBill coreHeavy ≤ 71358/100 | 1 | 5 | astra-w23 | med | L |
| 1.4 | hkg — KeygenFloor.hkg gives 380724 ≤ calls for every h and sk | 1 | 6 | astra-w23 | low | S |
| 1.5 | Identify the exact image used by every physical witness with the security target | 1 | 1 | astra-w23 | med | M |
| 1.6 | X0 — specialize Narrow.security_images2752_rankStep on the same images | 1 | 5 | astra-w23 | low | S |
| 1.6.1 | RankStepHoldsNarrow instantiated by RankSlicesAll | 1.6 | 6 | astra-w23 | low | S |
| 1.6.2 | RootCostV5N supplies the chosen root comparisons | 1.6 | 6 | astra-w23 | low | S |
| 1.6.3 | Discharge the 99 column targets via ColumnsTBoundsCells | 1.6 | 6 | astra-w23 | low | S |
| 1.6.4 | Use the three column sums of ColumnsTargets | 1.6 | 6 | astra-w23 | low | S |
| 1.6.5 | Validate the memory-safe replacement for the scalar and store proofs on both roots | 1.6 | 1 | astra-w23 | med | S |
| 1.6.5.1 | Check the folded scalar selector on the compiled cell inputs | 1.6.5 | 0 | astra-w23 | low | S |
| 1.6.5.2 | Check the store assembly at empty aligned set | 1.6.5 | 0 | astra-w23 | low | S |
| 1.6.5.3 | Check the rebuilt narrow rank consumer | 1.6.5 | 0 | astra-w23 | low | S |
| 1.7 | Close the conditional root in SecurityClose2752 on the final main revision | 1 | 0 | astra-w23 | low | S |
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
| 1.1.1.4.2 | Us — freeze the suffix row without reading the exterior raw table | 1.1.1.4 | 1 | astra-w23 | med | M |
| 1.1.1.4.2.1 | E — choose the retained input type | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.2 | enabled — define the activation predicate | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.3 | e — define the input record | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.4 | zeros — define completed-zero witnesses | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.5 | enabled_hi — agreement on Hi preserves activation | 1.1.1.4.2 | 0 | astra-w23 | med | M |
| 1.1.1.4.2.6 | e_hi — agreement on Hi preserves the input record | 1.1.1.4.2 | 0 | astra-w23 | med | M |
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
| 1.1.1.4.3 | Ub — freeze the branch row without reading the exterior raw table | 1.1.1.4 | 1 | astra-w23 | med | M |
| 1.1.1.4.3.1 | E — choose the retained input type | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.2 | enabled — define the activation predicate | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.3 | e — define the input record | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.4 | zeros — define completed-zero witnesses | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.5 | enabled_hi — agreement on Hi preserves activation | 1.1.1.4.3 | 0 | astra-w23 | med | M |
| 1.1.1.4.3.6 | e_hi — agreement on Hi preserves the input record | 1.1.1.4.3 | 0 | astra-w23 | med | M |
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
| 1.1.1.4.4 | Uo — freeze the owner row without reading the exterior raw table | 1.1.1.4 | 1 | astra-w23 | med | M |
| 1.1.1.4.4.1 | T — choose the owner input type | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.2 | N — choose the neighbour record type | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.3 | t — freeze owner inputs | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.4 | nb — extract leaf-neighbour data | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.5 | exitOne — specify the first finite return of one | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.6 | t_hi — equality on upperHiLeaf preserves inputs | 1.1.1.4.4 | 0 | astra-w23 | med | M |
| 1.1.1.4.4.7 | nb_F — leaf-fibre agreement preserves neighbours | 1.1.1.4.4 | 0 | astra-w23 | med | M |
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
| 1.1.1.10.5 |  suffix — the suffix function factors through rep | 1.1.1.10 | 0 | astra-w23 | med | M |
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
| 1.1.1.13.3.6 | hΔ — prove every gate has the common deep data | 1.1.1.13.3 | 0 | astra-w23 | high | M |
| 1.1.1.13.3.7 | hk — prove the secret is exactly key a s | 1.1.1.13.3 | 0 | astra-w23 | high | M |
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

## 2. Physical cache and menu

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 2 | Realize the cache, menu and physical panels on the selected image | 1.1 | 1 | astra-w19 | high | L |
| 2.1 | Install the physical cache | 2 | 1 | astra-w19 | med | M |
| 2.1.1 | Locate the selected visit and owner | 2.1 | 0 | astra-w19 | med | M |
| 2.1.2 | Show retained cache entries agree with that visit | 2.1 | 0 | astra-w19 | med | M |
| 2.2 | Construct the offered menu | 2 | 1 | astra-w19 | med | M |
| 2.2.1 | Certify offerAcrossCut at a physical lookup | 2.2 | 0 | astra-w19 | med | M |
| 2.2.2 | Recover the same selected packet after a save | 2.2 | 0 | astra-w19 | med | M |
| 2.3 | Run the menu on the coupled space | 2 | 1 | astra-w19 | med | M |
| 2.3.1 | Prove the required endpoint identities | 2.3 | 0 | astra-w19 | med | M |
| 2.3.2 | Connect the selected panels to slots | 2.3 | 0 | astra-w19 | med | M |

## 3. Heavy bill

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 3 | Close hH1 by LargePort.heavy_of_retained with 10^6 × largeBill coreHeavy ≤ 71358/100 | 1.3 | 6 | astra-w20 | low | S |
| 3.1 | sweepRetained for 78 live rows q ≥ 46 including sweepCharge | 3 | 4 | astra-w20 | med | M |
| 3.1.1 | Identify regular ∩ sweepAllowed with retained sweep histories | 3.1 | 4 | astra-w20 | low | S |
| 3.1.2 | Price sweep histories using singleton and late forest bounds | 3.1 | 4 | astra-w20 | med | M |
| 3.1.3 | Compute the eight disjoint exit brackets at fixed endpoint prices | 3.1 | 4 | astra-w20 | med | M |
| 3.1.4 | Certify the 78 weighted sweepTicks inequalities including S(30,16) | 3.1 | 4 | astra-w20 | low | S |
| 3.2 | firstRetained for 51 live rows q < 46 summing j < 26 with spillS | 3 | 4 | astra-w20 | med | M |
| 3.2.1 | Restrict the shared contact estimate 3.3 to first dates and average over targets | 3.2 | 4 | astra-w20 | med | M |
| 3.2.2 | Price all 51 original early rows including S(34,19) before multiplying by W | 3.2 | 4 | astra-w20 | low | S |
| 3.2.3 | Supply Recorded.Tables for the width 32 load 29 split shared with 3.3 | 3.2 | 3 | astra-w20 | med | M |
| 3.2.4 | Pass from firstOriginal to firstPrice by saving 1518252 ticks in the split cell | 3.2 | 4 | astra-w20 | low | S |
| 3.3 | middleRetained via FirstSource.middle on j ∈ [26,36) for 51 live rows without spill | 3 | 5 | astra-w20 | med | L |
| 3.3.1 | Select the physical first deep date and its eligible timelines | 3.3 | 5 | astra-w20 | low | S |
| 3.3.2 | Supply RequiredBooks on each supported timeline and endpoint | 3.3 | 3 | astra-w20 | high | L |
| 3.3.3 | Bound charges by installed rates and pass to the chronological history sum | 3.3 | 5 | astra-w20 | med | M |
| 3.3.4 | Sum histories using exact masks and average the target profiles | 3.3 | 5 | astra-w20 | med | M |
| 3.3.5 | Supply Bounds on compactTicks including the shared 3.2.3 split for midPrice | 3.3 | 4 | astra-w20 | med | M |
| 3.4 | finalDate via RouteDigits.final_of_paired for 408 unrestricted date cells | 3 | 5 | astra-w20 | low | M |
| 3.4.1 | Transport deepAt to a joint finite history with a loss bound | 3.4 | 5 | astra-w20 | low | S |
| 3.4.2 | Price history prefixes and closing moves with packed digits | 3.4 | 5 | astra-w20 | med | M |
| 3.4.3 | Supply L.valid via Packed.valid_bare | 3.4 | 5 | astra-w20 | low | S |
| 3.4.4 | Supply checks with one common cut per row for all eight pairedTicks caps | 3.4 | 4 | astra-w20 | med | M |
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
| 3.6.2 | Account for the heavy contribution to the 10 h check | 3.6 | 0 | astra-w20 | high | M |
| 3.6.3 | Check the 24 GiB per-module ceiling for the heavy dependencies | 3.6 | 0 | astra-w20 | high | S |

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
| 5 | Bound population exceptions and release the verifier opening | 1.1 | 1 | astra-w22 | high | L |
| 5.1 | Nonce concentration | 5 | 1 | astra-w22 | med | M |
| 5.1.1 | Count the permitted places per signing node | 5.1 | 0 | astra-w22 | med | M |
| 5.1.2 | Pay the repeat and concentration residuals | 5.1 | 0 | astra-w22 | med | M |
| 5.2 | Injection and inversion | 5 | 1 | astra-w22 | med | M |
| 5.2.1 | Prove the address map is injective on the selected family | 5.2 | 0 | astra-w22 | med | M |
| 5.2.2 | Separate the linked-event cases | 5.2 | 0 | astra-w22 | med | M |
| 5.3 | Verifier release | 5 | 1 | astra-w22 | med | M |
| 5.3.1 | Follow the signed opening to the selected visit | 5.3 | 0 | astra-w22 | med | M |
| 5.3.2 | Prove signal and StepsOff on every required path | 5.3 | 0 | astra-w22 | med | M |

## 6. Retained, interior and late bills

| id | statement | consumed by | stage | owner | risk | size |
|---|---|---|---:|---|---|---|
| 6 | Meet the three Bands inputs of images2752_low_bill_of_bands | 1.2 | 1 | astra-w17 | high | L |
| 6.1 | retain — sum of retainedAt ≤ 1136 + 123/1000 | 6 | 1 | astra-w17 | med | M |
| 6.1.1 | Prove each commonPairRow upper bound | 6.1 | 0 | astra-w17 | med | M |
| 6.1.2 | Certify the 69 width costs | 6.1 | 0 | astra-w17 | med | M |
| 6.1.3 | Connect the grid to dutyPrice and retainedAt | 6.1 | 0 | astra-w17 | med | M |
| 6.2 | joint — 2^20 totalCost exactRows ≤ 2530580843 | 6 | 1 | astra-w17 | med | M |
| 6.2.1 | Check the BandProof recurrence on supported traces | 6.2 | 0 | astra-w17 | med | M |
| 6.2.2 | Pay the complete selected fibres | 6.2 | 0 | astra-w17 | med | M |
| 6.2.3 | Accumulate the integer ticks | 6.2 | 0 | astra-w17 | med | M |
| 6.3 | late — lateSum ≤ 1144 | 6 | 1 | astra-w17 | med | M |
| 6.3.1 | Identify the checked late theorem with the Bands input | 6.3 | 0 | astra-w17 | med | M |
| 6.3.2 | Check its use of the same rates | 6.3 | 0 | astra-w17 | med | M |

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
| 9.1.1 | Name the data that remain fixed when the secret changes | 9.1 | 0 | astra-w23 | high | M |
| 9.1.2 | Separate Gen exceptions for each secret | 9.1 | 0 | astra-w23 | high | M |
| 9.1.3 | Prove only the needed upper answers agree off these exceptions | 9.1 | 0 | astra-w23 | high | M |
| 9.2 | Cross-key comparison at the same public observation | 9 | 1 | astra-w23 | high | M |
| 9.2.1 | Compare the two Builder outputs on the required projection | 9.2 | 0 | astra-w22 | high | M |
| 9.2.2 | Transport gateOther on queried cells only | 9.2 | 0 | astra-w23 | high | M |
| 9.2.3 | Compare the retained upper labels on matching histories | 9.2 | 0 | astra-w23 | high | M |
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
| 9.7.4 | Use hΔ at fixed exterior and hk at each key pair | 9.7 | 0 | astra-w23 | med | M |
| 9.5.2.1 | Check the compiled partial-probe theorem at the actual menu | 9.5.2 | 0 | astra-w21 | med | M |
| 9.5.2.2 | Transport the probe equality through the installed fee integrand | 9.5.2 | 0 | astra-w21 | med | M |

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
| 10.3.2 | Remove the unused aligned pages through scalar store assembly | 10.3 | 5 | astra-w23 | med | M |
| 10.3.3 | Recalculate overlap with earlier source savings | 10.3 | 0 | astra-w23 | med | M |
| 10.4 | Reduce numerical source | 10 | 1 | astra-w23 | med | M |
| 10.4.1 | Validate the F2, scale and shared bank replacements | 10.4 | 5 | astra-w23 | med | M |
| 10.4.2 | Validate low width and high sheet replacements | 10.4 | 5 | astra-w23 | med | M |
| 10.4.3 | Validate the retained ledger and grid representations | 10.4 | 5 | astra-w23 | med | M |
| 10.4.4 | Validate the remaining private literal pilots | 10.4 | 5 | astra-w23 | med | M |
| 10.4.5 | Reduce tracked source by the remaining measured deficit | 10.4 | 0 | astra-w23 | med | M |
| 10.5 | Certify the final size | 10 | 1 | astra-w23 | med | M |
| 10.5.1 | Regenerate the manifest from a clean checkout | 10.5 | 0 | astra-w23 | med | M |
| 10.5.2 | Compare hashes of generated sources | 10.5 | 0 | astra-w23 | med | M |
| 10.5.3 | Run the official source-size measurement on the submission | 10.5 | 0 | astra-w23 | med | M |
| 10.3.1.1 | Verify the committed direct imports on the chosen roots | 10.3.1 | 0 | astra-w23 | low | S |
| 10.3.2.1 | Check the three formulas at empty aligned set in quotes_empty | 10.3.2 | 0 | astra-w23 | low | S |
| 10.4.1.1 | Compare the generated bank outputs with all original statements | 10.4.1 | 0 | astra-w23 | low | S |
| 10.4.2.1 | Emit all width replacements and verify the redirects | 10.4.2 | 0 | astra-w23 | low | S |
| 10.4.3.1 | Certify equality of the reconstructed lists on every index | 10.4.3 | 0 | astra-w23 | low | S |
| 10.4.4.1 | Record each pending kernel result and withdraw failed variants | 10.4.4 | 0 | astra-w23 | low | S |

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
| 11.2.2 | Batch the fast step lane comparisons | 11.2 | 3 | astra-w23 | med | M |
| 11.2.3 | Replace the monotonicity scan by an adjacent-word comparison | 11.2 | 3 | astra-w23 | med | M |
| 11.2.4 | Check repeated endpoint padding | 11.2 | 3 | astra-w23 | med | M |
| 11.2.5 | Reduce contract and guard work on the remaining hot cells | 11.2 | 0 | astra-w23 | med | M |
| 11.3 | Reduce the rest of the graph | 11 | 1 | astra-w23 | med | M |
| 11.3.1 | Remove the timed ChainBins dependencies | 11.3 | 5 | astra-w23 | med | M |
| 11.3.2 | Budget the other heavy and retained computations | 11.3 | 0 | astra-w23 | med | M |
| 11.3.3 | Reconcile the runtime cost of source regeneration | 11.3 | 0 | astra-w23 | med | M |
| 11.4 | Check the whole submission | 11 | 1 | astra-w23 | med | M |
| 11.4.1 | Confirm the same target and toolchain as the final size run | 11.4 | 0 | astra-w23 | med | M |
| 11.4.2 | Measure the official clean run to completion | 11.4 | 0 | astra-w23 | med | M |
| 11.4.3 | Compare elapsed time with 36,000 seconds | 11.4 | 0 | astra-w23 | med | M |
| 11.2.1.1 | Check survivorTotals lookup at i+j | 11.2.1 | 0 | astra-w23 | low | S |
| 11.2.1.2 | Validate selected_exactRad_le on the new common selector | 11.2.1 | 0 | astra-w23 | low | S |
| 11.2.2.1 | Prove the 143-bit guard precludes carries | 11.2.2 | 0 | astra-w23 | low | S |
| 11.2.2.2 | Derive all 48 per-lane inequalities | 11.2.2 | 0 | astra-w23 | low | S |
| 11.2.3.1 | Prove the shifted word test implies adjacent comparisons | 11.2.3 | 0 | astra-w23 | low | S |
| 11.2.4.1 | Transport equality at both endpoints through weak monotonicity | 11.2.4 | 0 | astra-w23 | low | S |
| 11.3.1.1 | Confirm the 110 measured names are absent after full integration | 11.3.1 | 0 | astra-w23 | low | S |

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
| 12.2.2 | Check each block slice against its unchanged interval | 12.2 | 5 | astra-w23 | med | M |
| 12.2.3 | Recheck A through E under the queue memory cap | 12.2 | 0 | astra-w23 | med | M |
| 12.2.4 | Reduce any remaining failing cell, plane or guard peak | 12.2 | 0 | astra-w23 | med | M |
| 12.3 | Check the whole submission | 12 | 1 | astra-w23 | med | M |
| 12.3.1 | Record each module peak under the official checker | 12.3 | 0 | astra-w23 | med | M |
| 12.3.2 | Check every exit status and detect truncated runs | 12.3 | 0 | astra-w23 | med | M |
| 12.3.3 | Compare the maximum against 24 × 2^30 bytes | 12.3 | 0 | astra-w23 | med | M |
| 12.2.1.1 | Measure q=26 and q=27 at width 16 separately | 12.2.1 | 0 | astra-w23 | low | S |
| 12.2.2.1 | Join the five half-open ranges and recheck the block statement | 12.2.2 | 0 | astra-w23 | low | S |
