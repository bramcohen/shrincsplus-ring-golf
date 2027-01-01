# Whole-closure shrinking, immutable comparator symbols, and memory-safe flat bundling (`B3`)

Base revision: `origin/main` at `5e2c5d845281487cd9c622ea60b59400da7938e4`.
Companion budget note: `docs/reduction/ByteBudget2752.md` on `bramcohen/carbon-3-byte-budget` (`c590ebb3ac0482ea8e04e7b253255d93dd43b127`), item **`B3` (Rank 2)**.
Minifier empirical anchor: `bramcohen/minify-test-1231` at `f9d2b4ebb5fd92237ad64dcdc8a64a9801c2627b` (parent `cbe2fa0a927398491f329b8a7e62620b1d4981ad`).

---

## 1. Role in the 32 MiB budget and measured token census

Even after retiring the `29.28` MB `(u = 32, q = 29)` table cone (`B1`), rewiring and packing `LateDirectChecked` (`B2`), and landing `WritingPlan2752` + `LC` (`B4`), `FinalPProduct` `C1` (`B5`), and `RimArithmetic` table factoring (`B6`), the surviving unminified full closure (`~13,250–14,100` modules) sits at **`65.2 – 73.5` MB raw (`62.2 – 70.1` MiB)** — roughly twice the `33,554,432` B (`32.000` MiB) hard gate and `13×` the `1,000`-entry cap.

Applying only Stage `B3a` (the tested `dead3` dead-declaration pruner + comment/docstring/blank-line removal + 1-space indentation from `bramcohen/minify-test-1231` at `f9d2b4ebb5`, plus bundle `import`-header deduplication) reduces non-table proof/shared code by **measured `64.3%` (`0.357×`)** and surviving dense tables by **measured `8.6%` (`0.914×`)**, landing the full 22-input + 8-field `Certificate` closure at **`35.6 – 42.9` MB (`34.0 – 40.9` MiB)** — still **`+2.1` to `+9.4` MB over `32` MiB**.

A complete token-class census on the `27,453,925` no-import bytes surviving in `f9d2b4ebb5` (`5,827` modules of `SecurityClose2752 + Images2752`) shows where the post-`B3a` bytes sit:

| Token class in `f9d2b4ebb5` (excl. `507,592` B `import` lines & upstream `ShrincsGolf`) | Measured Bytes (B) | Share (%) | Action in Stage `B3b` |
|---|---:|---:|---|
| **Long identifiers ($\ge 6$ B)** | **5,962,599** | **21.7%** | Project-namespace collapse + safe top-level candidate symbol alpha-renaming |
| **Hex literals (`0x...`, `4.0` bits/char)** | **5,606,144** | **20.4%** | Shrunk first by `B4`–`B6`, then Base-85 string packing (`6.4` bits/char) on remaining `>64`-digit banks |
| **Whitespace & newlines** | **5,345,309** | **19.5%** | Strip non-layout spaces adjacent to delimiters/operators while preserving layout newlines & 1-space `by`/`do` indents |
| **Lean keywords & standard tactic names** | **3,730,932** | **13.6%** | Frozen (cannot rename language keywords or Mathlib tactics) |
| **Short identifiers ($1\text{--}5$ B)** | **2,977,874** | **10.8%** | Already compact; local binders left untouched |
| **Punctuation & operators** | **2,447,391** | **8.9%** | Frozen |
| **Small decimal literals ($1\text{--}4$ digits)** | **1,075,399** | **3.9%** | Frozen |
| **Large decimal literals ($\ge 5$ digits)** | **308,205** | **1.1%** | Convert to `0x...` hex (`-4` KB on `f9d2b4ebb5`, larger on unhexed supplier tables) |
| **Total no-import body** | **27,453,925** | **100.0%** | Scales to `35.6–42.9` MB on full post-`B1..B6` closure $\to$ **`24.5–29.4` MB (`23.4–28.0` MiB)** after `B3b` |

---

## 2. Complete list of declarations and identifiers that MUST keep their exact names

`leanprover/comparator` exports both `ShrincsGolf.Challenge` and `Solution` via `lean4export`, verifies that every target constant configured in `comparator.json` exists in `Solution` with the **exact same fully qualified Lean `Name`** and **alpha/definitionally identical exported kernel type** as in `ShrincsGolf.Challenge`, verifies that only the permitted axioms appear in the transitive dependency cone, and replays every exported declaration in a fresh Lean kernel. In addition, `verifier/check_submission.py` validates file paths and `import` headers, and Lean 4's elaborator resolves structure projections, dot notation, tactics, and custom syntax by name during `lake build Solution`.

Consequently, **`B3b` operates on an explicit default-deny rule outside `Uniform2754` candidate declarations**: an identifier is eligible for alpha-renaming **if and only if** it is a candidate-defined namespace or top-level declaration in `src/` (packaged into `ShrincsGolfCandidate/*`) AND does not belong to any of the five immutable categories below.

### 2.1 Category I — `Solution.lean`, `claim.json`, and `comparator.json` target declarations (100% Frozen)

1. **Mandatory root filenames and module name:**
   * `claim.json` (JSON keys frozen by `check_submission.py`, $\le 512$ B).
   * `Solution.lean` $\to$ top-level module **`Solution`** (frozen).
2. **Every declaration exported by `Solution.lean` and paired against `ShrincsGolf.Challenge` in `verifier/comparator.json`:**
   * The exact target constant names declared in `ShrincsGolf/Challenge.lean` and `comparator.json` (`solution` / `certificate`, `submission` / `candidate`, `verification_cycles` / `C`, or any namespace-qualified target such as `Solution.certificate : ShrincsGolf.Certificate Solution.submission 502029`).
   * **Hard rule in the renamer:** `Solution.lean` is **excluded from left-hand-side declaration renaming**. Every `def`, `abbrev`, and `theorem` declared in `Solution.lean` keeps its exact name and signature verbatim; only references inside `Solution.lean`'s proof/value bodies to renamed `ShrincsGolfCandidate.*` helper constants are substituted from the global rename map.

### 2.2 Category II — Every symbol in the upstream `ShrincsGolf` Challenge library (100% Frozen)

Because `ShrincsGolf.Challenge` is compiled against upstream `ShrincsGolf`, every constant, type, inductive constructor, structure constructor (`.mk`), and structure field projection in the `7` upstream `ShrincsGolf` modules appears directly in the exported kernel type of `ShrincsGolf.Certificate` and **must keep its exact name**:

* **Module & namespace names (`7` modules):**
  * `ShrincsGolf`, `ShrincsGolf.Parameters`, `ShrincsGolf.Oracle`, `ShrincsGolf.Riscv`, `ShrincsGolf.Programs`, `ShrincsGolf.Security`, `ShrincsGolf.Statements`; namespaces `ShrincsGolf` and `ShrincsGolf.Riscv`.
* **`ShrincsGolf.Parameters` (`27` symbols + constructors/fields):**
  * Constants: `BUDGET_KEYGEN`, `BUDGET_SIGN`, `COMPRESSION_TAIL_PARAMETER`, `VERIFICATION_CYCLES_PER_BYTE`, `VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR`, `VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR`, `LIFETIME`, `SECURITY_BITS`, `FAILURE`, `ORACLE_QUERY_RISCV_CYCLES`, `CYCLE_LIMIT`, `MEMORY_BYTES`, `MAX_PROGRAM_BYTES`, `MAX_SIGNATURE_BYTES`.
  * Type abbreviations: `Byte`, `Bytes`, `SecretKey`, `Message`, `PublicKey`.
  * Inductive `Program`, constructors `Program.keygen`, `Program.sign`, `Program.verify`, and `Program.budget`.
  * Structure `Sizes`, constructor `Sizes.mk`, field **`Sizes.signature`**, and `Sizes.Valid`.
  * Structure `Layout`, constructor `Layout.mk`, and fields **`Layout.message`**, **`Layout.secretKey`**, **`Layout.publicKey`**, **`Layout.signature`**.
* **`ShrincsGolf.Oracle` (`8` symbols):**
  * `Query`, `Query.blocks`, `HashSpec`, `Hash`, `World`, `withRandomOracle`, `hashCost`, `countedOracle`.
* **`ShrincsGolf.Riscv` (`36` symbols + constructors/fields):**
  * Structure `Image`, constructor `Image.mk`, fields **`Image.code`**, **`Image.data`**, `Image.byteSize`, `Image.Valid`.
  * Functions/predicates: `dataBase`, `layoutBuffers`, `DisjointBuffers`, `LayoutValid`, `initialMachine`, `rangeValid`, `accessValid`, `readBuffer`, `decodeInstruction`, `wordResult`, `memoryArgumentsValid`, `ordinaryStep`, `instructionCycles`, `fetch`, `hashArgumentsValid`, `hashInput`, `writeHash`, `execute`.
  * Inductive `WordOp` and constructors `add`, `sub`, `sll`, `srl`, `sra`, `mul`, `div`, `divu`, `rem`, `remu`.
  * Inductive `Instruction` and constructors `base`, `word`, `sraiw`.
  * Inductive `Exit` and constructors `success`, `failure`, `unfinished`.
  * Structure `Execution`, constructor `Execution.mk`, fields **`exit`**, **`state`**, **`cycles`**, **`compressions`**, and `Execution.charge`.
* **`ShrincsGolf.Programs` (`16` symbols + constructors/fields):**
  * Structure `Submission`, constructor `Submission.mk`, fields **`Submission.sizes`**, **`Submission.layout`**, **`Submission.image`**, and methods `Submission.run`, `Submission.honest`, `Submission.everyMessageSucceeds` (defined in `Security`/`Statements` closure).
  * `Input`, `Output`, `bytes`, `inputBuffers`, `initialState`, `readOutput`.
  * Structure `RunResult`, `RunResult.mk`, fields **`output`**, **`cycles`**, **`compressions`**.
  * Structure `HonestResult`, `HonestResult.mk`, fields **`success`**, **`compressions`**.
* **`ShrincsGolf.Security` (`14` symbols + constructors/fields):**
  * `SigningSpec`, `SigningLog`, `Adversary`, `WithinLifetime`, `Contains`.
  * Structure `Forgery`, `Forgery.mk`, fields **`message`**, **`signature`**.
  * `Submission.signingOracle`, `Submission.interact`, `Submission.checkForgery`, `Submission.game`, `Submission.securityExperiment`.
* **`ShrincsGolf.Statements` (`16` symbols — the eight `Certificate` fields):**
  * `Submission.Admission`, `Submission.Completeness`, `Submission.CompressionBudgets`, `Submission.VerificationCycles`, `Submission.VerificationCompressionLimit`, `Submission.Security`, `Submission.Termination`.
  * Structure **`ShrincsGolf.Certificate`**, constructor **`ShrincsGolf.Certificate.mk`**, and all **eight field names**:
    **`admission`**, **`completeness`**, **`compressionBudgets`**, **`verificationCycles`**, **`verificationCycleLimit`**, **`verificationCompressionLimit`**, **`security`**, **`termination`**.

*(Upstream `ShrincsGolf` files are NOT included in `ShrincsGolfCandidate/`; the candidate imports `ShrincsGolf` directly from the verifier workspace, so the renamer never touches those files and freezes every token matching their exported symbol table.)*

### 2.3 Category III — Permitted axioms and all external dependency packages (100% Frozen)

1. **Permitted axioms (`verifier/comparator.json`):**
   * `propext`, `Classical.choice`, `Quot.sound` (and core kernel primitives `Eq`, `Eq.refl`, `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `of_decide_eq_true`, `Bool`, `Nat`, `Int`, `BitVec`, `List`, `Array`, `Prod`, `Sigma`, `Subtype`, `Option`, `Sum`, `Fin`, `Empty`, `PEmpty`, `Unit`, `PUnit`, `True`, `False`, `And`, `Or`, `Iff`, `Exists`).
2. **Allowed external import roots (`verifier/check_submission.py`):**
   * Every module name, namespace, declaration, typeclass method, projection, tactic name, attribute, and option from `Init`, `Std`, `Lean`, `Batteries`, `Mathlib`, `ToMathlib`, `VCVio` (`OracleComp`, `OracleSpec`, `ProbComp`, `QueryImpl`, `EvalDist`, `WriterT`, `AddWriterT`, `StateT`, `QueryCache`), `RiscvZkvm` (`Rv64`, `MachineState`, `Instr`, `Reg`, `execInstrBr`, `getMem`, `setMem`, `getReg`, `setReg`, `pc`), `Sail`, `Aesop`, `Qq`, and `ProofWidgets`.

### 2.4 Category IV — Venue `import` path prefix (`ShrincsGolfCandidate.*`)

`verifier/check_submission.py` requires all candidate helper files to reside under `ShrincsGolfCandidate/` and use ordinary ASCII `import ShrincsGolfCandidate.<Helper>` headers (no `prelude`). Therefore:

* The directory name **`ShrincsGolfCandidate`** and the `import` prefix **`ShrincsGolfCandidate.`** are **frozen**.
* Helper basenames use short 2–3 character ASCII names (`ShrincsGolfCandidate/A0.lean .. ShrincsGolfCandidate/Z9.lean`, `4`–`5` bytes shorter than `ReaderPack41E001`).
* **Crucial Lean 4 distinction:** Module paths (`import ShrincsGolfCandidate.A0`) are completely independent of declaration `namespace` blocks inside the file! Inside `ShrincsGolfCandidate/A0.lean`, deep internal declaration namespaces such as
  `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752` (`133` B per occurrence!)
  are **not** checked by `check_submission.py` or `comparator` (which only checks that the exported DAG of `Solution` replays in the kernel!) and can be safely collapsed to short 2-character internal namespaces (`N0`, `N1`, …).

### 2.5 Category V — Lean 4 elaborator, dot-notation, custom-syntax, and tactic invariants inside candidate code

Even for purely internal candidate symbols (`src/*.lean`), six Lean 4 elaboration mechanisms resolve names dynamically or contextually and **must be preserved** so every bundled file elaborates without error:

1. **Custom parser, macro, elaborator, and `@[implemented_by]` providers (`28` modules in `ReaderPackPilot2752.md`, `ee5ab7ecc4`, `ReaderVenueRules2752.md`):**
   * All `syntax`, `macro`, `macro_rules`, `elab`, `elab_rules`, `notation`, `local notation`, `infix*`, `prefix`, `postfix` declarations and their string tokens (`shrincs_block`, `evalOptResultUnsafe`, `evalExprExprUnsafe`, and the `@[implemented_by ...]` target pairs in `E061`, plus the `26` `relab`/`extern` occurrences flagged in `ReaderPackPilot2752.md`) are **frozen** and kept in isolated single-module helpers.
2. **Candidate `structure` field names and `class` method names (`100%` frozen in `B3b-1`):**
   * Lean resolves `x.field`, `(.field)`, and `{ field := v }` (`structInst`) via the field's exact `Name` component after inferring the type of `x`. Moreover, candidate code defines structures whose field names deliberately match other candidate structures or Mathlib names (e.g., `.card`, `.val`, `.toNat`, `.size`, `.width`, `.price`, `.rates`, `.front`, `.guard`). Freezing **all** `structure`/`class` field identifiers eliminates every dot-projection and `{ field := ... }` collision risk while forfeiting `< 0.4` MB out of `~9.5` MB of long identifiers.
3. **Candidate `inductive` constructor names used with anonymous dot-shorthand (`.foo`):**
   * Lean resolves `.foo` (leading dot without type prefix) against the expected inductive type's constructor names. Freeze any candidate inductive constructor name that appears after a leading `.` token anywhere in the corpus (or freeze all candidate inductive constructor names: there are very few in `src/`, costing `< 0.08` MB).
4. **Local binders, theorem parameters, and `autoImplicit` variables (`100%` frozen in `B3b-1`):**
   * Notice from `lakefile.toml` lines 3–7 that `Uniform2754` compiles with `autoImplicit = true` and `relaxedAutoImplicit = true`. In addition, tactics (`rename_i`, `case tag`, `induction x with | succ n ih`, `rcases`, `simp [h]`, `rw [h]`) and named-argument call sites `(kg := kg)`, `(D := g.D)` reference parameter and local hypothesis names verbatim!
   * Therefore, **`B3b` never renames parameter binders, `variable` binders, `let`/`have` local bindings, or tactic-introduced hypothesis names**. Because local binders in `src/` are already short (`k`, `i`, `j`, `q`, `a`, `r`, `h`, `lo`, `hi`, captured in the `2.98` MB `< 6` B bucket of §1), freezing all binders loses almost nothing and guarantees zero named-argument or tactic breakage.
5. **Compiler options and attribute names:**
   * All `set_option` keys (`autoImplicit`, `maxHeartbeats`, `maxRecDepth`, `exponentiation.threshold`, `Elab.async`, `debug.skipKernelTC`) and attribute names (`simp`, `ext`, `norm_cast`, `instance`, `reducible`, `irreducible`, `inline`, `implemented_by`) are frozen.
6. **Environment-verified renaming protocol (zero-guesswork guarantee):**
   * Rather than guessing identifier resolution by regex, build the rename table directly from **Lean's own `.olean` / InfoTree constant resolution** (the exact declaration dependency DAG already extracted by `dead3` on the development build!):
     * Every token in `src/` that `InfoTree` resolves to a global constant `c` belonging to `Uniform2754` (and not in Categories I–V above) is mapped to a unique base-62 2–3 character name `z00 .. zZZ` assigned by decreasing frequency (`Huffman` / rank order: top `52` constants get `1–2` chars, next `3,200` get `2` chars, rest get `3` chars), and every `namespace` segment of `Short2755.*` / `Alias29.*` / `Uniform2752*` / `Uniform2754*` is mapped consistently via the exact span offsets recorded in Lean's `InfoTree`!
     * Because `InfoTree` records the **exact byte span and resolved fully qualified `Name`** of every constant reference and `open` directive, replacing spans from `InfoTree` cannot accidentally touch a local binder, a structure field, a tactic keyword, or a Mathlib constant that happens to share a short suffix!

---

## 3. Two-tier `Pack41-Safe` flat bundler (`carbon-2` Linux 24 GiB OOM prevention)

### 3.1 Why uniform 64-module `Pack41` bundling aborts on 24 GiB Linux

`docs/reduction/ReaderPackPilot2752.md` §"Memory exposure in the full tree" and `build-quirks.md` document the exact failure mechanism of uniform 64-member bundling:

* Even in the `int3m` queue, `64`-member `Pack41` helpers containing `PairedLowWidthRun` checks (`E290`: `16B6..19B6` at `16.8–18.7` GB; `E354`: `15B6` at `16.8` GB) **aborted**!
* On the Linux verifier (`24` GiB hard `MemoryMax`, `MemorySwapMax = 0`), Lean worker RSS is **`2.6–6.8×` macOS RSS** (`PairedHighStep9`: `37.98` GiB Linux vs `5.7` GB macOS; `Alias29Check28B`: `23.34` GiB Linux vs `6.3` GB macOS).
* Merging two or more `decide +kernel` or `eval%` declarations into a single `.lean` file retains kernel WHNF reduction caches and elaborator expression arenas across declarations inside one `lean` worker process, turning two `13` GiB checks into one `> 24` GiB cgroup OOM kill (`SIGKILL`, exit 137).
* Conversely, merging lightweight proof files saves only **`1.72` CPU s per eliminated launch** (`orig003 -> B003`), so bundling beyond what is needed to clear the **`1,000`-entry gate** buys negligible speed while risking OOM.

### 3.2 Two-tier partition specification (`803 – 933` total entries $\le 1,000$, max file $< 2.0$ MiB $\le 8.0$ MiB)

After `dead3` removes `~3,800–4,500` zero-live-declaration modules from the `~13,500`-module post-`B1..B6` closure, `~9,000–9,700` live modules remain. Partition them into two disjoint tiers under `ShrincsGolfCandidate/`:

1. **Tier 1 — Isolated Heavy & Parser-Provider Modules (`260 – 350` flat files, `1` original module per file):**
   A module is placed in Tier 1 (never merged with any other module) if **any** of the following holds:
   * It contains `decide +kernel`, `eval%`, `shrincs_block`, or custom `syntax` / `elab` / `@[implemented_by]` providers (`28` parser providers);
   * Its unminified body exceeds `80,000` B (e.g. `FullLowDefs`, `EndExact78Closed2752`, `FusionEarly34DataClosed2752`, `ScaleAdaptiveCompact*`, `Cell*Defs`);
   * Its recorded queue peak exceeds `1.8` GB macOS RSS (`~5.0` GiB Linux RSS) or `maxHeartbeats ≥ 4,000,000` / `maxRecDepth ≥ 25,000`.
   *(With `7` unchosen Product cells omitted, `98` width-shared `Step*` files + `99` `cBank_3` splits removed by `C1`, `106` `Load15/17` files removed by `LC`, and `756` `(1, 29)` files removed by `B1`, the entire surviving closure has **`~260 – 350`** such modules — fitting easily in `1`-per-file isolation!)*
2. **Tier 2 — Topologically Packed Lightweight Proof & Definition Modules (`540 – 580` flat files, `~15–18` members/file, `45–75` KB/file):**
   * The remaining `~8,700–9,350` pure tactic/definition modules have small ASTs (`~2.5–3.5` KB post-`B3b`) and zero large kernel reductions.
   * Group them along topological levels with **four hard caps per Tier-2 helper**:
     1. Member count $\le 20$ modules (down from `Pack41`'s `64`);
     2. Post-`B3b` byte size $\le 120,000$ B (well below `8,388,608` B);
     3. Transitive `.olean` import fan-in cap: never merge two modules from disjoint top-level cones (e.g. keep `Signer/Verifier` RISC-V bundles separate from `Alias29/Chain/Product` rational-arithmetic bundles so no single Tier-2 worker maps both `RiscvZkvm` and `Product` `.olean` graphs at once);
     4. Wrap each non-final member in `section ... end` closing its open namespaces and resetting `set_option` values so options never leak into later members (`ReaderPackPilot2752.md`).
3. **Packaging-only `KTC` injection:**
   * Prepend `set_option debug.skipKernelTC true` (`38` B $\times 850 \approx +32.3$ KB total) to packaged helper files only during submission materialization (never in development `src/`), deferring kernel checking to `comparator`'s mandatory single-threaded replay (`TimeBudget2752.md` `KTC`).

---

## 4. Expected byte savings and validation sequence

| Sub-pass of `B3` (applied sequentially *after* `B1, B2, B4, B5, B6` on the `65.2 – 73.5` MB surviving raw graph) | Sequential Byte $\Delta$ (MB = $10^6$ B) | Basis (`measured` vs `estimated`) |
|---|---:|---|
| **`B3a-1` · `dead3` declaration reachability from `Solution`** (deletes `~3,800–4,500` zero-live-decl modules & unused theorems/`#print axioms`) | **`-21.5` to `-23.0` MB** | **Estimated** from **measured** `-12.27` MB beyond layout on `40.26` MB `cbe2fa0a92` (`-30.48%`, `f9d2b4ebb5`) |
| **`B3a-2` · Comment, docstring, blank-line & 1-space layout stripping + Tier-2 `import` dedup** (net of `+0.03` MB `KTC` lines) | **`-7.8` to `-8.1` MB** | **Estimated** from **measured** `-4.77` MB layout on `53.97` MB `01f2b8d812` + **measured** `-0.51` MB `import` lines on `f9d2b4ebb5` |
| **`B3b-1` · `InfoTree`-guided internal namespace collapse & top-level `Uniform2754` declaration alpha-renaming** (Categories I–V frozen) | **`-5.5` to `-8.2` MB** | **Estimated** from **measured** `5.96` MB $\ge 6$-byte identifiers on `27.45` MB `f9d2b4ebb5` (`~9.5` MB on full post-`B3a` closure, freezing fields/binders/externals) |
| **`B3b-2` · Non-layout delimiter whitespace tightening** (spaces around `, ( ) [ ] ⟨ ⟩ :=`, preserving all newlines & leading layout spaces) | **`-1.7` to `-2.6` MB** | **Estimated** from **measured** `5.35` MB residual whitespace in `f9d2b4ebb5` (`~7.5` MB on full post-`B3a` closure) |
| **`B3b-3` · Base-85 ASCII string packing on surviving `>64`-digit hex banks** (`S11` decoder, `6.4` vs `4.0` bits/byte, outside hot kernel loops) | **`-1.3` to `-2.7` MB** | **Estimated** from **measured** `5.61` MB `0x` hex literals in `f9d2b4ebb5` after discounting `B4`–`B6` cuts |
| **Total `B3` (`B3a` + `B3b`) sequential reduction** | **`-37.8` to `-44.6` MB** *(from `65.2–73.5` MB raw $\to$ **`24.5 – 29.4` MB = `23.4 – 28.0` MiB** packaged)* | **`+4.15` to `+9.05` MB (`+3.96` to `+8.63` MiB) spare margin below `33,554,432` B**, **`803–933` entries $\le 1,000$**, max file **`< 2.0` MiB $\le 8.0$ MiB** |

### Validation protocol (no local Lean runs; executed via `primary`'s queue / Linux VM)

1. **Dry-run byte & policy audit (pure Python, zero Lean processes):** Run `B3a + B3b + Pack41-Safe` emitter into a staging folder and run `verifier/check_submission.py` to confirm `entries ≤ 1,000`, `max_file ≤ 8,388,608` B, `total_bytes ≤ 33,554,432` B, valid `claim.json`, ASCII module names, and allowed `import` roots.
2. **Pilot elaboration & `comparator` check (`50`-helper subset on `primary`'s Linux VM):** Materialize a miniature `Solution.lean` exporting a test `ShrincsGolf.Certificate`-typed theorem (or `VerifierLimits2752` from `TimeBudget2752.md` probe `M3`), run `lake build Solution`, `lean4export`, and `comparator`, verifying identical Challenge/Solution statement types, `permitted_axioms = {propext, Classical.choice, Quot.sound}`, and peak worker RSS `< 14` GiB.
