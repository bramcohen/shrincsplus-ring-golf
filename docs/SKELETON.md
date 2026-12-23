# Skeleton: the whole certificate from its leaves

`src/Uniform2754Skeleton.lean` states one theorem, `certificate_of_leaves`, that derives
`Certificate candidate C` from every item not yet proved. This page lists those items, what
each breaks into, and what evidence exists. The aim: every leaf stated in Lean and checked
numerically before bulk proof effort is spent on it.

Status of the skeleton file itself: written 23 December, not yet compiled.

## Two things the skeleton does not yet say

1. **It is about the wrong candidate.** The target is 2,753 bytes. The only `Submission` in
   Lean is `Alias29.Images.candidate` with `signature := 2755`. The 2,753 design
   (`Uniform2753Frozen.md`) keeps the few-time signature and changes the four upper trees.
   No images, parameters or admission proof exist for it in Lean.
2. **The upper trees are not a separate branch of the proof.** Whatever the hypertree needs
   is inside the reduction (leaf R below), which is unbuilt.

So the skeleton below is the right shape with the wrong constant. Re-pointing it means a
2,753 `candidate` and re-proving every leaf that mentions it: A, I1 to I5, and R. The six
price leaves P1 to P6 are about the few-time signature, which the 2,753 design keeps.

## Level 1: the hypotheses of `certificate_of_leaves`

| leaf | statement | kind | depends on the candidate |
|---|---|---|---|
| A | `candidate.Admission` | proved (not a hypothesis) | yes |
| I1 | `candidate.Completeness` | images | yes |
| I2 | `candidate.CompressionBudgets` | images | yes |
| I3 | `candidate.VerificationCycles C` | images | yes |
| I4 | `C ≤ signature * 200` | arithmetic | yes |
| I5 | `candidate.VerificationCompressionLimit` | images | yes |
| I6 | `candidate.Termination` | images | yes |
| P1 to P5 | `Inputs batchedTargets` | few-time signature prices | no |
| P6 | `largeBill (during deepRate) ≤ batchedDeep / 10^6` | few-time signature prices | no |
| R | a `Screen (machinePrograms candidate) player Q` for all players, `3 ≤ Q ≤ 2^127` | reduction, upper trees included | yes |

## Level 2: what each leaf breaks into

"Numeric evidence" means a script that evaluates the leaf's two sides and shows the
inequality with its margin. Where the column says "not identified" I have not found one;
that is a gap in this table, not a claim that none exists.

### Prices (few-time signature)

| leaf | target μG | best Lean statement | its open hypotheses | numeric evidence |
|---|---|---|---|---|
| P1 `three` | 1,870.231 | `byGrid`, `w2-three` | `cap` (per cell grid sum ≤ cap), `bound` (overrun ≤ reserve) | C++ replay `jointcover_*.cpp`; forecast 1,870.230648 |
| P2 `complete` | 376.549 | `complete`, main | `Paid i` for each of 25 rows | not identified |
| P3 `incomplete` | 508.130 | `checkedInvoice`, main | `hasPrices`; a `CellCheck` per active cell | D1 generator `tools/d1_tariffs.py` |
| P4 `late` | 1,144.000 | `weightedLateClosed`, `w6-late-assembly` | none | 66 direct prices replayed independently |
| P5 `retained` | 1,069.326 | `batchedRetained`, `w7-warm-midpoint` | `Current`, `Due guide E`, terminal ≤ 117.578906; proves warm 958.920, not 951.624 | warm generators under `generators/warm/` |
| P6 `deep` | 1,012.982 | `deep_of_accounts`, `w5-owner-followups` | ten, listed in `ROADMAP.md` 2a | not identified; main's proved bound is 1,798.640 |

The budget arithmetic over these targets is proved (`batchedRoom`): 247.423 μG unallocated.

Block structure. `BLOCK_STATE.md` defines one block form (entry state, arrivals, thinning,
fold). Terminal and Warm use it. Three-roles, Late and Incomplete were not mapped to it.
The fold across blocks is evaluated row by row and re-checked by the kernel; there is no
single linking theorem. A skeleton in the intended shape would replace P1 to P6 by: one
`block_le` per block class, and one `row_le` that folds it. That restatement is not done.

### Reduction (R)

Fields of `Screen` (`Alias29ColumnScreen.lean:18`), with what `bramcohen/amine` has written:

| sub-leaf | field | written | numeric evidence |
|---|---|---|---|
| R1 | `D`, `includes`: the query set contains everything the images can ask | no | none |
| R2 | `setup`, `keys`, `lower`, `prior`: sampling matches the original | `factory` for `setup`; `Replay.extPrior` (`Alias29ColumnBranching.lean:21`) is exactly `prior`, given R1 | none |
| R3 | `other`, `pos`, `bound`: queries outside the search are paid for | assumed | the number only: `Stopped.budget` proves `extras Q ≤ 2.791/2^128` on main; nothing checks that it is the right number |
| R4 | `laws` | assumed | none |
| R5 | `traces`: the abstract game dominates what the images do | assumed for a stake whose average dominates; per key that is a different quantity from the payoff | none |
| R6 | `rest`, `small`: the two loss terms fit their budgets | assumed | none, including the player-path exception q·2^-128 |

Evidence column per Amine's search of 23 December: every `.py`, `.sh`, `.md` and `.csv` on
`main` and his branch for the six quantities involved, and a read of the four
`generators/alias29*.py` scripts. Nothing was run. No script mentions any of them.

**Open gap in R5.** `Screen.traces` is per key. The written work bounds an average. Amine's
reading: an average that dominates cannot be turned into the per-key statement, because the
stake at a key has no relation to the real game at that key. Two ways out, neither proved:

- (a) a new per-key statement: the real game's chance at `k` is at most
  `stake k - gap k - exceptional k`;
- (b) change `Screen` so the premise is an inequality between averages. The one theorem
  that consumes `traces`, `Ledger.stoppedTop`, splits keys into strong and usable per key,
  so that step would be redone on averages. Not checked to be possible.

#### Where the upper trees are (reader's trace, 23 December; statements read, nothing built)

- **The leader's 17 vendored modules contain no hypertree theorem.** They bound an abstract
  search game. Merkle and WOTS appear only as per-query cost rows (`tagCost`) and every
  non-message query is one constructor, `Adv.other`. Their top theorem
  (`ideal_secure_maxform_r97_avg_2899`, `DetFMBridge2899.lean:283`) leaves three hypotheses
  open (`hoth`, `hMF`, `hC2`). Their scheme-level reduction is not vendored here.
- **We reuse their game and coupling lemmas, not their bound.** Cited from our side:
  `detGame_eq_blind`, `detFMHyp_of_adaptiveEarlyHit`, `detBad_imp`, `XkT_prob_eq`. Not used:
  their max-form theorem, `tagCost`, the WOTS hit bounds, `MaxFormHyp`, `Cov2Hyp`.
- **In our chain the upper trees enter only through `Screen`.** Not through the Ledger (no
  tree type in it), and through the game only as one constant (`Alt131.c`).

| `Screen` field | changes if the upper trees change and the few-time signature does not |
|---|---|
| `D`, `setup` | yes: `tr 3`, `siteBook`, `book`, 21,549 sites |
| `includes` | yes: the footprint of the scheme's queries |
| `other`, `pos`, `bound` | yes: the rates in `otherExtras` |
| `prior` | only through `D` |
| `laws` | yes: the failure index type is `Fin 512 × Fin 992 × Fin 512 × Fin 412` |
| `traces` | yes, through the plan, reward and thresholds |
| `rest`, `small` | constants only |
| `hn` | no |

The right-hand column is the reader's inference from the types, not a proved statement.

Amine's finer split of the same fields (23 December, from names and definitions, nothing
compiled). U = upper-tree shape, F = few-time signature or message hash, G = neither:

| field | U | F | G |
|---|---|---|---|
| `D`, `includes` | `siteBook`, `book` | message queries `msg r m`, secret-address queries `secretAt sk m` | |
| `setup` | all (`Tree.plan`) | | |
| `keys`, `lower`, `prior` | the draw (`policyAt` on a cell) | | the proofs of `prior` and `extPrior` |
| `other`, `pos`, `bound` | `leafRate`, `rootRate` inside `otherExtras` | | the statement; the `Q/2^256`, `Q/2^330` terms |
| `f`, `laws`, `u` | undecided: four failure sets over layers ≤ 3, namespace `Fts`, using `FieldTree` and `ringQ` | undecided | |
| `traces` | masks (undecided) | `Stopped.Comparison`, the signing game | |
| `rest` | `residualBudget`, a tier constant | | |
| `small` | | `lossCap`, the player-path term | |
| `hn`, the range of `Q` | | | all |

No field is few-time-signature only. Redone for different upper trees: `includes`
(`siteBook`, `book`), `setup`, `keys`, the Stage numbers and `residualBudget`.

Upper-tree material that exists on `main` but is in the import closure of none of
`Ledger.security`, `Ledger.screened`, `Ledger.direct`: `Alias29Sr*` and `Alias29Tree*`
(25 files, the nested search model), `Uniform2754Calls*` (28 files, call and work moments
for "the signing top and the three intervening hypertrees"), `Uniform2754Images*` and
`Transport*` (69 files, image soundness and charges). `factory` builds the `setup` field
but `Screen` does not import it.

So there is no hypertree leaf to state yet. A skeleton in the intended shape needs R split
into: (R-top) the statements about HT0 to HT3 that produce `setup`, `includes`, `laws` and
`bound`, and (R-fts) the comparison `traces` with its loss terms.

### Images (I1 to I6)

No statement of any field exists for the candidate, but whole-run theorems about the images
do (Dan's reading of 23 December, `seam/FIELDS.md` on his branch; `keygenPhysical` checked
by the lead at `Alias29SrVerified.lean:25`). Statements were read, not proof bodies.

| image | whole-run theorem on main | gives | open |
|---|---|---|---|
| keygen | `keygenPhysical`, no hypotheses | output = ideal key; compressions ≤ 491,162; cycles ≤ `Cycles.keygen` < 2^36 | nothing for termination beyond a short corollary |
| sign | `SignPhysical.run` (`Alias29SignPhysical.lean:29`) | output = ideal program; compressions = ideal's; cycles < `CYCLE_LIMIT` | hypothesis `Links` for the initial sign state; nothing on main concludes it |
| verify | none | three section theorems only (520 cycles, 119 steps, 283 steps / 397 cycles) | the whole run |

Per field:

| leaf | keygen | sign | verify |
|---|---|---|---|
| I6 termination | proved in substance | conditional on `Links` | absent |
| I3, I5 verification cycles and compressions | n/a | n/a | absent; no `C` chosen; gates are `C ≤ 551,000` and compressions ≤ 2,259 |
| I2 compression budgets | deterministic bound 491,162 is above `BUDGET_KEYGEN` 395,263, so a moment statement is needed; none exists | numeric certificate exists (`moment_lt`), expectation statement absent | n/a |
| I1 completeness | keygen success proved | matches ideal under `Links` | no statement that verify accepts what sign outputs |

Coverage by image, files with step theorems: keygen 8, sign 46, verify 3. The verify image
is the least covered and carries three of the five fields.

## What "reasonable confidence up front" needs, in order

1. A 2,753 `candidate`: parameters and three images, with `admission`.
2. This file compiled, then re-pointed at that candidate.
3. Every "not identified" above replaced by a script and a margin, or by "no evidence".
4. P1 to P6 restated in block form, if the per-block statements are to be the leaves.
5. R split into an upper-tree part and a few-time-signature part, each stated.

After that, what remains is running and shrinking Lean.
