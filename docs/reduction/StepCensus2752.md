# Proof steps for security at 2,752 bytes

**1284 steps** on the route from the fixed image to an unconditional security theorem and the three resource checks.

| Stage | Evidence | Steps |
|---|---|---:|
| 0 | Unresolved stub | 502 |
| 1 | Approach known | 196 |
| 2 | Estimate or numbers checked | 15 |
| 3 | Paper written | 144 |
| 4 | Paper audited | 68 |
| 5 | Lean written | 337 |
| 6 | Lean validated on main | 22 |

| Risk of restatement | Steps |
|---|---:|
| low | 442 |
| med | 696 |
| high | 146 |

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

* Section 2 uses astra-w19 `ReaderPhysicalCensus2752.md` at `ba9a29c00c084569764b8aa96aa4dbf5262a762b`.
* Section 3 uses astra-w20 `HeavyStepCensus2752.md` at `e202e7cd4f2a59dab8be8b6672175f6f78e39636`.
* Section 5 uses astra-w22 `NonceCensus2752.md` at `b4ea3ba41015dc34983c4a1448295e01cc8380db`.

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
| 3.2.3.5 | Combine words_complete with Concrete.physical_of_tables for middle_of_tables | 3.2.3 | 5 | astra-w20 | low | S |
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
| 3.3.1.3 | deep_route supplies regularity for gate | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.1.4 | Recover Paid.prior for all earlier dates | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.1.5 | Recover Meeting.blocked at the selected date | 3.3.1 | 5 | astra-w20 | low | S |
| 3.3.1.6 | Select a canonical enumerated large arc family by flag | 3.3.1 | 5 | astra-w20 | med | S |
| 3.3.1.7 | Verify demand and length for supported first choices | 3.3.1 | 5 | astra-w20 | med | S |
| 3.3.1.8 | Average the pointwise inequality over assignments and targets and sum marked flags | 3.3.1 | 5 | astra-w20 | low | S |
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
| 3.3.3.2 | Recover chronological records from ordered helper tapes injectively | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.3 | Sort the disjoint union of guards, arrivals and first positions with tie rules | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.4 | Verify adjacent visits by signed intervals including terminal tips | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.5 | Install Ranked and Ground into physical_schedule | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.6 | Apply guard lag 9 and 10 and exit minima to the ledger contributions | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.7 | Eliminate partial root matchings and the R sinks | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.8 | Combine common_charge with charge_offer to give Paid.Charged | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.9 | Apply column_of_tables with Refers, blocked and nonnegative column cost | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.10 | Combine basic_columns, waived_columns and forced_columns into NearArc.Costs | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.3.11 | Use Selected, Enumerated and Books in cost_from_books to supply PositionBounds | 3.3.3 | 5 | astra-w20 | med | S |
| 3.3.4 | Sum histories using exact masks and average the target profiles | 3.3 | 5 | astra-w20 | med | M |
| 3.3.4.1 | Project physical histories onto central blocks preserving missing turns | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.2 | Place the compulsory arrival inside m and remove its extra factorial cost | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.3 | Sum inclusive misses over the common target before exact inversion | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.4 | Separate first-one and forced contributions over seven target bits | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.5 | Convolve a single changed block with ordinary blocks | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.6 | Apply terminal guard before contracting the date bands | 3.3.4 | 5 | astra-w20 | med | S |
| 3.3.4.7 | Identify the resulting envelope with compactTicks of install | 3.3.4 | 5 | astra-w20 | med | S |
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
| 3.4.1.2 | For 40…43 apply closeOuter to the whole event before regrouping the charge | 3.4.1 | 4 | astra-w20 | low | S |
| 3.4.1.3 | Preserve restricted joint tariff legality and identify decoded center count | 3.4.1 | 5 | astra-w20 | med | S |
| 3.4.1.4 | Propagate the allowance for every coherent frame and telescope at the root | 3.4.1 | 5 | astra-w20 | med | S |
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
| 3.4.2.2 | Recover the joint census by indexed reads at the compatible profiles | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.3 | Compute four premium dates and preserve both shifted center prices | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.4 | Bound packed digit coefficients to prevent carries | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.5 | Match reversed triangular indices to the original polynomial coefficients | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.6 | Share checkpoints across even dates and preserve the selected cut | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.7 | Pool Skip, Old and Join closing moves by destination | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.8 | Fuse the last two phases without an intermediate cut | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.9 | Sum penultimate marked splits with binomial multiplicity before componentwise ceilings | 3.4.2 | 5 | astra-w20 | med | S |
| 3.4.2.10 | Use result_eq for paired_eq and apply earlyTicks_bound through late_exact | 3.4.2 | 5 | astra-w20 | low | S |
| 3.4.3 | Supply L.valid via Packed.valid_bare | 3.4 | 5 | astra-w20 | low | S |
| 3.4.3.1 | Use same4 at depth nine to show nonnegative evaluate | 3.4.3 | 5 | astra-w20 | low | S |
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
| 5.1.2.5.1 | Prove Room for the actual usable histogram | 5.1.2.5 | 1 | astra-w22 | high | L |
| 5.1.2.5.1.1 | Bound each usable before-table multiplicity by its full target capacity | 5.1.2.5.1 | 0 | astra-w22 | high | L |
| 5.1.2.5.1.2 | Partition leftover capacity among unusable rows with the right key marginal | 5.1.2.5.1 | 0 | astra-w22 | med | M |
| 5.1.2.5.2 | Template.poolIndex retains the population equivalence | 5.1.2.5 | 5 | astra-w22 | low | S |
| 5.1.2.5.3 | Draw.free on the declared fibres gives the free coordinates | 5.1.2.5 | 5 | astra-w22 | low | S |
| 5.1.2.6 | Specialize ColumnLaw to physical rows with the installed mask | 5.1.2 | 1 | astra-w22 | high | L |
| 5.1.2.6.1 | Prove law by disintegrating the actual sampling map | 5.1.2.6 | 0 | astra-w22 | high | L |
| 5.1.2.6.2 | Prove live_eq on usable members after overlay | 5.1.2.6 | 0 | astra-w22 | med | M |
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
| 5.1.2.9 | PoolCount combines completePopulation, scannedPopulation and selectedPopulation | 5.1.2 | 5 | astra-w22 | low | S |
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
| 5.3 | Place every launch marker on the physical PM projection | 5 | 1 | astra-w22 | med | L |
| 5.3.1 | Count.Grid.physical transfers count bounds to places | 5.3 | 5 | astra-w22 | low | S |
| 5.3.2 | Supply RunGrid fields from the installed exchange | 5.3 | 1 | astra-w22 | med | L |
| 5.3.2.1 | Identify hash on the completed table | 5.3.2 | 0 | astra-w22 | med | M |
| 5.3.2.2 | Identify common retained data on every fibre | 5.3.2 | 0 | astra-w22 | med | M |
| 5.3.2.3 | Identify pay with the actual ordered payments | 5.3.2 | 0 | astra-w22 | med | M |
| 5.3.2.4 | Identify gate predicates on all genuine packets | 5.3.2 | 0 | astra-w22 | med | M |
| 5.3.2.5 | Instantiate grid and loc for every place | 5.3.2 | 0 | astra-w22 | med | M |
| 5.3.2.6 | Build facts from physical prefix and grant witnesses | 5.3.2 | 0 | astra-w22 | med | M |
| 5.3.3 | Split the unconditional destination population as retained base × Vp at each p | 5.3 | 3 | astra-w22 | med | M |
| 5.3.3.1 | Construct destEquiv including unusable trials | 5.3.3 | 0 | astra-w22 | med | M |
| 5.3.3.2 | Prove splitP by erasing exactly the genuine quarter packets | 5.3.3 | 0 | astra-w22 | med | M |
| 5.3.3.3 | Transport the PM marginal without conditioning on usability | 5.3.3 | 0 | astra-w22 | med | M |
| 5.3.4 | Cover I by bad or a marked clearIssue with a repeat | 5.3 | 3 | astra-w22 | med | M |
| 5.3.4.1 | Select the first offending launch and its place | 5.3.4 | 0 | astra-w22 | med | M |
| 5.3.4.2 | Expose the retained projection witness for the marker | 5.3.4 | 0 | astra-w22 | med | M |
| 5.3.4.3 | Show the observed repeat evaluates on the actual Vp | 5.3.4 | 0 | astra-w22 | med | M |
| 5.4 | Bound nonce repeats on each marked fibre and price the global exception | 5 | 5 | astra-w22 | med | S |
| 5.4.1 | catalogRare gives exceptional fraction at most 2^(-1500) | 5.4 | 5 | astra-w22 | low | S |
| 5.4.1.1 | Comparison.price splits heavy, crowded and clipped failures | 5.4.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.1 | Bound heavy preimages by backward row exposure | 5.4.1.1 | 3 | astra-w22 | low | S |
| 5.4.1.1.1.1 | Erase the current row while retaining the prior target set | 5.4.1.1.1 | 3 | astra-w22 | low | S |
| 5.4.1.1.1.1.1 | Check disjoint row addresses in each ordered path | 5.4.1.1.1.1 | 0 | astra-w22 | low | S |
| 5.4.1.1.1.2 | Iterate the exponential moment for the inverse image size | 5.4.1.1.1 | 3 | astra-w22 | low | S |
| 5.4.1.1.1.2.1 | Compute the one-step coefficient bound 1 + 2^(-56) | 5.4.1.1.1.2 | 2 | astra-w22 | low | S |
| 5.4.1.1.1.2.2 | Verify the final exponent at the actual maximum path length | 5.4.1.1.1.2 | 0 | astra-w22 | low | S |
| 5.4.1.1.2 | Bound bucket occupancy above 2048 | 5.4.1.1 | 3 | astra-w22 | low | S |
| 5.4.1.1.2.1 | Specialize the row moment to a singleton output | 5.4.1.1.2 | 0 | astra-w22 | low | S |
| 5.4.1.1.2.2 | Compute the occupancy threshold from the atom bound | 5.4.1.1.2 | 2 | astra-w22 | low | S |
| 5.4.1.1.3 | clippedTail bounds the fluctuation of the clipped shared-row comparison | 5.4.1.1 | 5 | astra-w22 | low | S |
| 5.4.1.1.3.1 | Off-diagonal mean is at most 63 fee / 64 | 5.4.1.1.3 | 3 | astra-w22 | low | S |
| 5.4.1.1.3.1.1 | Use a two-coordinate swap for distinct inputs | 5.4.1.1.3.1 | 0 | astra-w22 | low | S |
| 5.4.1.1.3.1.2 | Diagonal term is zero by definition | 5.4.1.1.3.1 | 2 | astra-w22 | low | S |
| 5.4.1.1.3.2 | Clip both bucket masses before diagonal subtraction | 5.4.1.1.3 | 3 | astra-w22 | low | S |
| 5.4.1.1.3.2.1 | Compute cap as 2048 × 2^20 × fee | 5.4.1.1.3.2 | 2 | astra-w22 | low | S |
| 5.4.1.1.3.2.2 | Show clipping is inactive for light vectors on uncrowded rows | 5.4.1.1.3.2 | 0 | astra-w22 | low | S |
| 5.4.1.1.3.3 | Bound the change after exposing one coordinate and sum the squares | 5.4.1.1.3 | 3 | astra-w22 | low | S |
| 5.4.1.1.3.3.1 | Compare the two affected output buckets | 5.4.1.1.3.3 | 0 | astra-w22 | low | S |
| 5.4.1.1.3.3.2 | Apply the prefix moment to the conditional differences | 5.4.1.1.3.3 | 0 | astra-w22 | low | S |
| 5.4.1.2 | Compute 512 × 992 × 512 × 412 ≤ 2^37 and total catalog size ≤ 2^320 | 5.4.1 | 2 | astra-w22 | low | S |
| 5.4.2 | allComparisons bounds each ordered first test off the catalog exception | 5.4 | 5 | astra-w22 | low | S |
| 5.4.2.1 | Descend a repeated half or quarter to distinct earlier inputs | 5.4.2 | 3 | astra-w22 | low | S |
| 5.4.2.1.1 | Specialize Width.prior and earliest to this owner | 5.4.2.1 | 0 | astra-w22 | low | S |
| 5.4.2.2 | Quarter position zero costs at most one atom | 5.4.2 | 3 | astra-w22 | low | S |
| 5.4.2.2.1 | Replace the two distinct entries and sum over the projected answer | 5.4.2.2 | 0 | astra-w22 | low | S |
| 5.4.2.3 | Later steps use the comparison indexed by the two opposite labels | 5.4.2 | 3 | astra-w22 | low | S |
| 5.4.2.3.1 | Fix both opposite labels before replacing the two entries | 5.4.2.3 | 0 | astra-w22 | low | S |
| 5.4.2.3.2 | Apply pairSum in the fixed tuple and then freshness | 5.4.2.3 | 0 | astra-w22 | low | S |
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
| 5.4.3.3.6 | Prove GrantHide for both owner rows via message_eq | 5.4.3.3 | 0 | astra-w22 | med | M |
| 5.5 | Inject marked places into the common real payments and service charges | 5 | 1 | astra-w22 | high | L |
| 5.5.1 | distinct gives an injection into Fin (2^40) × Fin 15 assuming RealFacts | 5.5 | 5 | astra-w22 | low | S |
| 5.5.1.1 | trace identifies deleted reads before payment as external queries | 5.5.1 | 0 | astra-w22 | med | M |
| 5.5.1.2 | gateCoverage turns every unreleased deleted query into a Q input | 5.5.1 | 0 | astra-w22 | med | M |
| 5.5.1.3 | grantLocality excludes earlier release before this launch | 5.5.1 | 0 | astra-w22 | med | M |
| 5.5.1.4 | clear excludes inputs before the chosen stop | 5.5.1 | 0 | astra-w22 | low | S |
| 5.5.1.5 | init equates the witness and common real initial states | 5.5.1 | 0 | astra-w22 | low | S |
| 5.5.1.6 | step transports equal states across undeleted reads | 5.5.1 | 0 | astra-w22 | med | M |
| 5.5.1.7 | payment recovers the same place at the witness ordinal | 5.5.1 | 3 | astra-w22 | med | M |
| 5.5.1.7.1 | Compare the two completions through skips and earlier failed visits | 5.5.1.7 | 0 | astra-w22 | med | M |
| 5.5.1.7.2 | Preserve the first payment index even if success at that place differs | 5.5.1.7 | 0 | astra-w22 | med | M |
| 5.5.1.7.3 | Derive the 15 bound only for the capped subrun | 5.5.1.7 | 0 | astra-w22 | med | M |
| 5.5.1.7.4 | Bound call index by 2^40 from the horizon | 5.5.1.7 | 0 | astra-w22 | low | S |
| 5.5.2 | Instantiate ServiceFacts at each chosen sign | 5.5 | 1 | astra-w22 | high | L |
| 5.5.2.1 | init gives agreement at zero | 5.5.2 | 0 | astra-w22 | low | S |
| 5.5.2.2 | localRecordRecovery decodes a deleted fresh input at the same place | 5.5.2 | 0 | astra-w22 | high | L |
| 5.5.2.3 | writer transports an earlier sign using lastWriter | 5.5.2 | 0 | astra-w22 | high | L |
| 5.5.2.4 | coupled transports fresh reads without input | 5.5.2 | 0 | astra-w22 | med | M |
| 5.5.2.5 | other transports remaining instructions | 5.5.2 | 0 | astra-w22 | med | M |
| 5.5.2.6 | apart excludes sign and star at one index | 5.5.2 | 0 | astra-w22 | low | S |
| 5.5.2.7 | ordinal identifies call numbers from equal sign times | 5.5.2 | 0 | astra-w22 | med | M |
| 5.5.2.8 | padding exhibits a paid window for each uninterrupted sign | 5.5.2 | 0 | astra-w22 | med | M |
| 5.5.2.9 | middle yields mid and a unique decoder on the first divergent hit | 5.5.2 | 0 | astra-w22 | med | M |
| 5.5.3 | NonceSlots charges middle hits or disjoint padded sign intervals | 5.5 | 5 | astra-w22 | low | S |
| 5.5.3.1 | Check 15 ≤ 26 for weakening the capped payment allowance | 5.5.3 | 2 | astra-w22 | low | S |
| 5.5.3.2 | Transport the sign windows to the physical 3115008 padding charge | 5.5.3 | 0 | astra-w22 | med | M |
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
| 5.6.2 | Supply Source.Fits for actual retained trials | 5.6 | 1 | astra-w22 | med | L |
| 5.6.2.1 | Attach the common menu and identify the raw table | 5.6.2 | 0 | astra-w22 | med | M |
| 5.6.2.2 | Match the installed seeds to the source | 5.6.2 | 0 | astra-w22 | med | M |
| 5.6.2.3 | Match the returned top and roots | 5.6.2 | 0 | astra-w22 | med | M |
| 5.6.2.4 | Check salt and message coordinates | 5.6.2 | 0 | astra-w22 | med | M |
| 5.6.2.5 | Discharge gate Keeps for the relevant sites | 5.6.2 | 0 | astra-w22 | med | M |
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
| 5.7.2 | Establish the upper gate across distinct secret keys | 5.7 | 1 | astra-w22 | high | L |
| 5.7.2.1 | Compare raw coefficients from both compatible sources | 5.7.2 | 0 | astra-w22 | med | M |
| 5.7.2.2 | Compare prescribed chain packets for two different keys | 5.7.2 | 0 | astra-w22 | high | L |
| 5.7.2.3 | Prove equality of Builder source words at all leaves and nine positions | 5.7.2 | 0 | astra-w22 | high | L |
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
| 5.8.3.3 | Supply historyCore with valid chronological issue rows | 5.8.3 | 0 | astra-w22 | med | M |
| 5.8.3.4 | Prove later for the first observed release | 5.8.3 | 0 | astra-w22 | med | M |
| 5.8.3.5 | Bind signed to the actual paid ticket and returned bytes | 5.8.3 | 0 | astra-w22 | high | L |
| 5.8.3.6 | Supply seen from the verifier trace | 5.8.3 | 0 | astra-w22 | med | M |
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
| 5.8.6 | Establish signal from the scan event even on residual trials | 5.8 | 1 | astra-w22 | high | L |
| 5.8.6.1 | Identify an unsigned heard matching frame with the η observation | 5.8.6 | 0 | astra-w22 | med | M |
| 5.8.6.2 | Choose scan arguments or prove signal separately when I or L holds | 5.8.6 | 0 | astra-w22 | high | L |
| 5.9 | Supply hL_pop on the pre-exchange tape population | 5 | 1 | astra-w22 | med | L |
| 5.9.1 | hL_pop_of_preExchange combines hcov, hnt and hpair | 5.9 | 6 | astra-w22 | low | S |
| 5.9.1.1 | Build equiv from E₀ × Tp N to Ω₀ and redo exchange for each suffix | 5.9.1 | 0 | astra-w22 | med | M |
| 5.9.1.2 | Compute hN from N ≤ 2^40 ≤ 2^127 | 5.9.1 | 2 | astra-w22 | low | S |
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
