# Glossary

This file defines terms that the supporting notes in `docs/` use before, or without, defining them. It serves both the 2,752 candidate and the 2,753 fallback, since the notes it covers concern the few-time signature that both keep ([CHECKLIST.md](CHECKLIST.md), section 2.1). Every entry cites the public file (and line or declaration) its definition comes from; an entry says nothing that its source does not say. Terms the notes use that have no definition anywhere in the public repository are listed at the end, under "Terms used but not defined in the public documents", with the notes that use them.

Line numbers refer to `main` at the commit that last changed this file.

## Units

- **μG.** The unit in which the few-time-signature prices are booked: 10^-6 · 2^-127. *Source:* docs/SKELETON.md:127 ("in μG (10^-6·2^-127)"); docs/CHECKLIST.md, "Start here" (prices "booked in μG on the price sheet").
- **tick.** 2^-20 μG, so 1 μG = 2^20 ticks. *Source:* `src/Uniform2754CarrierLink.lean:220` ("1 tick = 2^-20 microG"); `src/Uniform2754CarrierStopTable.lean:17`; docs/archive/Uniform2754ChainRepairPhysicalAudit.md:34 ("scale 2²⁰ ticks per μG").

## The six price lines (checklist section 2.1)

- **three** (item 2.1.3). The "Three roles" charge of the price sheet; its best Lean statement is `byGrid`. *Source:* docs/CHAIN_PLAN.md:119; docs/SKELETON.md:1922 (leaf P1).
- **complete** (item 2.1.4). The "Complete sizes from four" charge; Lean statement `complete`, with a `Paid i` hypothesis for each of 25 rows. *Source:* docs/CHAIN_PLAN.md:120; docs/SKELETON.md:1923 (leaf P2).
- **incomplete** (item 2.1.5). The "Incomplete" charge; its physical obligation is `Physical.IncompleteRowsSound D` (`src/Uniform2754IncompleteRowsSound.lean:194`), which on the `checkedInvoice` route is supplied, not a separate open input (CHECKLIST.md item 2.1.5), and its invoice on main is `checkedInvoice`. *Source:* docs/CHAIN_PLAN.md:121; docs/SKELETON.md:1924 (leaf P3); [IncompleteRowsSound.md](IncompleteRowsSound.md).
- **late** (item 2.1.1). The "Late" charge, made of three pieces: direct, incomplete and projected. *Source:* docs/CHAIN_PLAN.md:125; docs/SKELETON.md:745-749; docs/CHECKLIST.md item 2.1.1 sub-items.
- **late incomplete.** The incomplete piece of `late` (not item 2.1.5): its target is 384,789,314 ticks, and `weightedIncomplete_of_series` proves `pooled incomplete ≤ 384789314` from its series checks. *Source:* docs/SKELETON.md:745-746; `src/Uniform2754LateIncompleteSeries.lean:17-19` (namespace `…Lag.Physical.Late.Rows`).
- **retained** (item 2.1.2). The charge for the retained words of the lower loads (D2), booked as warm + terminal (plus a 0.123 μG truncation fee). *Source:* docs/CHECKLIST.md item 2.1.2; docs/CHAIN_PLAN.md:76 ("Lower loads D2 retained words": warm, terminal, radius) and :122-124.
- **warm.** The first part of `retained`; main books `warm := 951624/1000`. *Source:* docs/CHAIN_PLAN.md:122; `src/Uniform2754ChainPhysicalInvoiceBatched.lean:14`.
- **terminal, Terminal.** The second part of `retained`, "Terminal including overflow and pruning", reserved at 117.578906 μG. BLOCK_STATE.md uses "Terminal" for this class and its source files, and the Terminal is one of the two classes that use the block form. *Source:* docs/CHAIN_PLAN.md:123; docs/BLOCK_STATE.md:3-4; docs/SKELETON.md:1931-1932.
- **deep** (item 2.1.6). The higher-load charge: the forecast books 1,011.985 μG "for higher loads" (the booked target is 1,012.982, CHECKLIST.md item 2.1.6), which is the sum of the four D1 rows of the same table; as a certificate leaf it is `largeBill (during deepRate) ≤ batchedDeep / 10^6`. *Source:* docs/CHAIN_PLAN.md:111, :115-118; docs/SKELETON.md:1909 (leaf P6).
- **D1, D2.** Three meanings are in use; no document defines the letters. **(A) Load ranges of the price sheet** (CHAIN_PLAN, by use): D1 is the high loads ("the deep term capped at 2,731"), D2 the lower loads ("the ordinary term capped at 4,980"); docs/CHAIN_PLAN.md:74-76, :115-126, :1056. Also followed by BLOCK_STATE.md:185-193, Uniform2754D1DataTables.md and IncompleteRowInputs.md:5 ("the Incomplete line (D2, …)"). **(B) The incomplete price line's module and tool family** (`Uniform2754IncompleteD1*`, `Stem.D1.bound`, `tools/d1_*.py`, the `docs/d1_*.sha256` manifests): docs/SKELETON.md:771, :780, :1924 and IncompleteAssignment.md throughout. Under (A) that same line is in D2, so the two meanings contradict each other on it. **(C)** docs/SKELETON.md:611 only: "the restricted two-target diagnostics (D1 retained prefix, D2 two-target joint)". Undecided from the text: IncompleteRowInputs.md:37 and IncompleteRowsSound.md:35, :68 ("stopped D1 moments"). When writing, say "high loads" / "lower loads" or name the line; do not use the bare letters. *Source:* a reading of every use in docs/*.md, 24 December.

## Block state (BLOCK_STATE.md, AGE.md)

- **companion.** An entity whose state is a `Status`: `centered`, `pending`, or `released`. In the block state, `k` is the virtual number of companions already present and `q` the total companion count (live, tracked diverged, and untracked pool). *Source:* docs/BLOCK_STATE.md:14, :130, :150; `src/Alias29ContactsPairStatus.lean:7-10`.
- **release, released.** The step of a companion to `Status.released b …`, which records the departure block; this step is what the notes call divergence. Its age is `min 4 (b-a)`. AGE.md adds that a release leaves its outgoing bit fixed. *Source:* docs/BLOCK_STATE.md:130-131; `src/Alias29ContactsPairStatus.lean:10`; docs/AGE.md:7.
- **tier.** One of the age buckets x, y, z of diverged companions: x, y, z count the diverged companions of age 1, 2 and 3, each capped at 4. Older and `pending` companions are not tracked by tier. *Source:* docs/BLOCK_STATE.md:19-20, :132-134; `src/Alias29ContactsPairWindow.lean:9-17`, :30-42 (`Fits`).
- **cohort x / y / z.** AGE.md tabulates multipliers by cohort x, y, z. These are the letters of the `Window` tiers (ages 1, 2, 3), and AGE.md's zero row for x agrees with the age-1 rule of zero arrival weight, but AGE.md does not itself state the identification. *Source:* docs/AGE.md:7-17; docs/BLOCK_STATE.md:132-133, :142.
- **tags.** The fields `tx`, `ty`, `tz` of a `Window`, one per tier: `coveredBy` requires every companion of that age to have `badge ≤ budget t`, where `budget` is 1, 2, 4 for t = 0, 1, 2. The rejoin rate of a released companion also depends on its tag. *Source:* `src/Alias29ContactsPairWindow.lean:23-25`, :36-38; docs/BLOCK_STATE.md:137-139.
- **follow-alongs.** The component `f` of a block's entry state `(k, h, f)`: the companions that arrive at the very start of the block, by tier with their tags. `f` is chosen adversarially at entry and does not persist. *Source:* docs/BLOCK_STATE.md:19-22.
- **entry state, exit state.** "Entry state" is `(k, h)`, with `f` the adversary's choice. "Exit state" is the state after the block's early and late arrivals (after thinning, `(s, h')` with `s ≤ k + e + l`), or "none" when the block is left. *Source:* docs/BLOCK_STATE.md:24-26, :39-40.
- **early degree, late degree.** The exponents `e` and `l` of `early^e late^l` in a block's coefficient polynomial, that is, the numbers of early and late arrivals in the block. AGE.md applies its rates to that polynomial before extracting the two degrees. *Source:* docs/BLOCK_STATE.md:25, :32-33; docs/AGE.md:19.
- **block slot.** A position within a block. AGE.md's age formula 4j+h−s−1 (release at slot s, observed at slot h, j blocks later) counts four slots per block. The public notes do not define a slot further. *Source:* docs/AGE.md:7.
- **alias, outer (offsets).** The two kinds of offset that AGE.md tests: the ordinary aliases ±1024 and the outer −1023(1−2(t mod 2)), with ±1024, ±512, ±513 used for the guard. *Source:* docs/AGE.md:7.
- **retained outer.** The earliest outer, which is designated retained, so every other outer has s > 0. *Source:* docs/AGE.md:19.
- **retained alias.** The alias of the first mandatory inner, retained only if present; a class with aliases and no pairs has one retained alias. *Source:* docs/AGE.md:19.

## Incomplete line (IncompleteAssignment.md, IncompleteRowsSound.md, IncompleteRisk.md)

- **D (`GapData`).** The family of selected rows, one per (date index j : Fin 44, width index : Fin 3, load index : Fin 28). D stores one selected alternative at each minimum in the replay, and the obligation concerns the intended D, not every D. *Source:* `src/Uniform2754IncompleteRowsSound.lean:186`; docs/IncompleteRowsSound.md:27-33.
- **`Assembly.Paid D`.** The proposition that, for every served cell (date in `inRange`, load q ≥ 4) and every gap length up to `gapLimit q (t+11)`, `Bills` holds for the row `D j k i`. `Assembly.sound` turns it into `IncompleteRowsSound D`, and `Assembly.budget` into the bound on `totalCost gapRows`. *Source:* `src/Uniform2754IncompleteAssembly.lean:87-105`.
- **ticket law; "conditional on the ticket law".** `occurrenceCost` averages an event over buckets and, uniformly, over tickets `r : Ticket`. The ownership argument holds "under the same independent ticket law and paid-prefix comparison as D1", and step 1 of IncompleteRowsSound.md ("Ticket law and stop") is the comparison with that product law. IncompleteRisk.md's confidence ratings assume this law. *Source:* `src/Alias29ContactsPartition.lean:18-19`; docs/archive/Uniform2754ChainRimPostLagGapOwnership.md:3; docs/IncompleteRowsSound.md:64-71; docs/IncompleteRisk.md:7-8. (What a ticket is: see the final section.)

## Early contraction (EARLY_CONTRACTION.md)

- **pin.** A forced node `(date, site)`: `abbrev Pin := ℕ × Site`. *Source:* `src/Uniform2754HighSourceOrderedEventOrdLab.lean:19-20`.
- **window W.** The set of nodes the generator works on: dates 11 through 13, signed coordinates −4 through 5, omitting each root and the path at 11. A coordinate is −2 times the displacement from the path modulo 2049. *Source:* docs/EARLY_CONTRACTION.md:29-31.

## Gate plan (Uniform2754GatePlan.md)

The gate plan has its own "Terms used" table (gate, family, literal, routes K, E and W, I2 final, union) at docs/Uniform2754GatePlan.md:21-32.

- **I2 final.** The import closure of the current conditional final theorem (FinalBands21 and FinalPacketEvidence21): 5,435 files, 131.95 MiB, 24.0 CPU h. *Source:* docs/Uniform2754GatePlan.md:31.
- **PairedHigh port.** Task S2: swapping the 35 PairedHigh table modules for modules whose literals are rebuilt by `eval%` from the existing Lean generator. *Source:* docs/Uniform2754GatePlan.md:96-98.

## Carrier (Uniform2754HighLoadCarrierVacuity.md)

- **B and s, as in "s > B".** In the start-side carrier close, B is the depth of a shape, the first deeper failure (`B i := j`, with j ≤ 26), and s is the block-aligned offered start date (`s % 4 = 0`, `s ≤ 36`, and `j ≤ s`). The carrier note states the same: t at a first deeper failure, and s the next multiple of four including t. *Source:* `src/Uniform2754HighLoadCarrierClosePaid.lean:21-24`; `src/Uniform2754HighLoadCarrierClose.lean:9`, :16; docs/archive/Uniform2754ChainRepairPhysicalCarrier.md:7.

## Indices

- **width.** One of the three values `Width u := u=16 ∨ u=32 ∨ u=64`; Lean rows index them by `k : Fin 3`. *Source:* `src/Alias29ContactsInitial.lean:25`; `src/Uniform2754IncompleteRowsSound.lean:186`.
- **load.** The row index q of a price row, `q = i.val + 1` with `i : Fin 28`. Rows (loads) are summed independently, and BLOCK_STATE.md reads `q` as the total companion count. *Source:* docs/IncompleteRowsSound.md:10; docs/BLOCK_STATE.md:148-150.

## Terms used but not defined in the public documents

Each of these is used in the notes named, and no public file in `docs/` or `src/` defines it. Where a partial statement exists, it is given as a pointer, not as a definition.

| term | used in | what the public files do say |
|---|---|---|
| primary | BLOCK_STATE.md:3, :6, :83-108, :125, :203 | a role that writes rulings and passes questions on to Bram (BLOCK_STATE.md:6); it is the relay name of the project lead (stated here by the lead, 24 December) |
| ticket | IncompleteRisk.md, IncompleteRowsSound.md, Uniform2754HighSourceOrderedChain.md:5 ("q helper tickets") | declared: `abbrev Ticket := Route × Ranks` (`src/Alias29ExactDraw.lean:10`, namespace `Alias29.Digest`), with `Ranks := Fin (255^15)` and `Route := Fin 64 × Fin (2^46)` (`src/Alias29Layout.lean:8-9`); prose restatement at Uniform2754HighSourceOrderedChain.md:113 |
| date | most notes ("date t", "first failure t") | no prose definition; it is the step index of a ticket path: `turn x j` reads bit `j` of the route and `path` applies `step` once per `j` (`src/Alias29ExternalEvent.lean:15-19`, range `j < 44` at :30); "the digit at date t is read from component t/4 ONLY" (Uniform2754HighSourceOrderedChain.md:115) |
| forest | EARLY_CONTRACTION.md ("keeps the complete forest"), IncompleteAssignment.md, IncompleteRowInputs.md ("second-forest branch") | two uses. Ordered side: "the ordinary-side branching forest" with forest masses by depth (`src/Uniform2754HighSourceOrderedEventOrdForestDef.lean:4`, :9; that file's docstring marks it a draft, not built). Incomplete notes: used, never defined; no definition found for "second-forest branch" |
| shared set | EARLY_CONTRACTION.md:3, :21 | no definition; nearest: "the remaining polynomial keeps all terms supported on two or more pins on one leg" (`src/Uniform2754HighSourceOrderedEventOrdPinCluster.lean:3-6`) and "retain only groups of at least two pins" (`...OrdPinShared.lean:4-5`); also `...OrdPinSharedBudget.lean:26-27` |
| root leg | EARLY_CONTRACTION.md:22 | not defined as a phrase; a leg is: "the leg x → c (dates t → t+1) is canonical for the pin set P: x is a root, or c has no root parent and x is the least pinned parent of c" (`canonLeg`, `src/Uniform2754HighSourceOrderedEventOrdRec2.lean:27-29`); roots are "one per date, sibling of the target path" (Uniform2754HighSourceOrderedChain.md:293) |
| carrier, "carrier line" | Uniform2754D1DataTables.md:5 | the carrier argument, docs/archive/Uniform2754ChainRepairPhysicalCarrier.md ("Paying for the boundary carrier only while it is needed"); the Lean close is "the D1 high-load start side" (`src/Uniform2754HighLoadCarrierClose.lean:4`); no public definition found (searched src docstrings, docs and docs/archive, 24 December) |
| B1, "B1 pilots" | Uniform2754GatePlan.md:8, :17 | "B1 pilots on the B1 working branch" (three commits, not public); neither "B1" nor "pilot" is defined; no public definition found (searched src docstrings, docs and docs/archive, 24 December) |
| CH24 | Uniform2754GatePlan.md:16, :302; Uniform2754HighSourceOrderedChain.md:5 | used as the name of a working branch; CHAIN_PLAN.md's transition checklist numbers its items CH1 to CH19 (from docs/CHAIN_PLAN.md:1046) and has no CH24; no public definition found (searched src docstrings, docs and docs/archive, 24 December) |
| block (as a unit of time) | Uniform2754HighSourceOrderedChain.md:5 ("one 4-day block"), AGE.md, BLOCK_STATE.md | dates 4m .. 4m+3: "the digits of dates 4m .. 4m+3 (one 4-aligned block) are a function of component m of Vector11" (Uniform2754HighSourceOrderedChain.md:116); `Vector11` has eleven components (`src/Alias29PathRanks.lean:9`). BLOCK_STATE.md defines the block's state and step |
