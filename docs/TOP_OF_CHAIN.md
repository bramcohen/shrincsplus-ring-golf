<!-- Supporting note for checklist item 2.4.2. Consolidates read-only reviews of public main, 23–24 December 2026. Status: a reading of source, not a build; nothing here is proved in Lean unless it cites a theorem that is. Progress is tracked in CHECKLIST.md. -->

# The top of the chain as it stands on `main`

**What this note is.** One page on what the highest public security statement, `fundedMessages21`,
says, what is proved under it without any assumption about the candidate's verification, and what
its hypotheses leave open. It serves checklist item 2.4.2 ([CHECKLIST.md](CHECKLIST.md), section
2.4) and does not repeat that item's per-hypothesis detail; it links to it. It concerns the old
point (2,754-era literals, the 2,753 fallback line). The 2,752 candidate has no counterpart
statement on `main`. Terms: [docs/GLOSSARY.md](GLOSSARY.md).

## Orientation (unnumbered)

**Status in six lines** (each claim is the page's own; the section named shows it).

> 1. The price inequalities are not joined to the top theorem: no theorem on `main` goes from the fit theorems (`Inputs`, `fit`, `batchedFit`) to the top's price inputs, and no term of `Inputs` is constructed (section 4).
> 2. No concrete instance of the top theorem's input exists: there is no concrete `Service` term `z` on `main`, hence no `LocalMatches` proof for one and no link from a submission's programs to `candidateRun z` (section 7).
> 3. All verification content sits in hypotheses not yet constructed: nothing in the theorem forces `receipts` to carry verification, `receipts` is constructed nowhere, and `exec` is trivially inhabited (sections 3 and 5; in the global line of section 10, the unconstructed `global` carries it instead). On the direct route the same content sits in Trace (12) and input 1, also unconstructed (checklist 2.4.3).
> 4. Nothing here was built; citations were checked by grep, and the top's import closure reaches modules that are not in the repository (sections 4 and 13).
> 5. What each unconstructed input (`okRun`, `exec`, the pins, `paid`) needs, and the smallest known path to an instance: section 14 (from reading only).
> 6. How each of the six price items reaches the top input it feeds, and two cross-cutting findings: retained bounds the actual side where the top takes the posted one, and the top's pool rejects the batched figures by 225.23 μG: section 15 (from reading only).

**The competition statement.** A submission (`Submission`, `ShrincsGolf/Programs.lean:13`) is three
RISC-V program images, keygen, sign and verify, with their sizes and layout; its certificate has eight
fields (`ShrincsGolf/Statements.lean:69-78`), and this page is about one, `security`.
`Submission.Security` (`ShrincsGolf/Statements.lean:55-59`) says: for every adversary and every `Q ≥ 1`,
the probability that the adversary wins the strong-unforgeability experiment while the whole experiment
makes at most `Q` hash calls is at most `Q / 2^SECURITY_BITS`, with `SECURITY_BITS = 127`
(`ShrincsGolf/Parameters.lean:40`). In the experiment (`ShrincsGolf/Security.lean:84-106`) the adversary
gets the public key, may query the hash and a signing oracle, and wins by submitting a message and
signature that verify and that the signer never returned, with at most `LIFETIME = 2^40` signing
requests (`ShrincsGolf/Parameters.lean:36`); the hash calls counted are those of keygen, signing, the
adversary and the final check (`ShrincsGolf/Security.lean:102-106`). The `ShrincsGolf` modules are the
competition package's statements, vendored unchanged ([README.md](../README.md), the `src/ShrincsGolf/` row).
*The ideal comparison.* `IdealSecure programs` (`Alias29ColumnContest.lean:80-83`) is the same bound for
the same game run over Lean programs (`Programs`, :46-47) in place of machine images, and
`security_of_ideal` (:563) turns `IdealSecure ideal` into `sub.Security` given `hout` (the submission's
outputs equal the ideal's, for every hash function) and `hcalls` (the ideal makes no more hash calls).
The top theorem, `fundedMessages21`, concludes that bound for `ideal := candidateRun z`, for one adversary
and one `Q` (sections 1, 7 and 8); "the reduction" is the coupling that a constructor of its `receipts`
hypothesis would have to supply (end of section 5). On `main` this is the receipts route, or `HasCoupling`
(`Uniform2754FinalCandidateSecure.lean:67`) in the global line. The direct route in
docs/reduction/Uniform2754WorkerThreeDependencies.md restates it as Trace (12), without `Fresh.Kept.Execution` or receipts.

**Signature sizes.** 2,752, 2,753, 2,754 and 2,755 are signature sizes in bytes. A "point" is a size with
its parameter set, and a "line" the design and documents at one point.
- **2,752: the target**, "the 2,752 candidate". A 2,753 entry was accepted on 23 December, so the target
  moved to 2,752 bytes ([CHECKLIST.md](CHECKLIST.md), "Target note"); its parameters are kept in the private
  repository, and it has no statement on `main`.
- **2,753: the fallback**, "the 2,753 fallback line", which keeps the same few-time signature.
- **2,754: the old point this page describes.** The library keeps the name `Uniform2754` from that earlier
  target ([README.md](../README.md)), and `candidateRun z` is typed at `Kept.size = ⟨2754⟩`
  (`Uniform2754ImagesKeptBytes.lean:10`); its price literals are the 2,754-era ones the 2,753 line keeps.
- **2,755: the old in-Lean candidate** (section 8), whose defining module is excluded (below).

**"Candidate" has four senses here**, kept apart as follows: (a) "the 2,752 candidate", the target above;
(b) "the old in-Lean candidate", the 2,755-byte design behind `machinePrograms candidate` in
`KeyFloor.three` (section 8); (c) the Lean names `candidateRun z` (the ideal programs the top bounds) and,
unrelated, `candidate` in `Direct guide candidate` (`Uniform2754ChainRimAges.lean:642`, a price table
`Band → Tables`, section 4); (d) "the candidate world", the tuple of section 5, paired with "the dispatch
world". "The candidate's verification" (section 2) means `z.check`.

**Excluded modules.** `src/` imports generated table modules that are not in the repository: large literal
tables, certificates and table wrappers written by scripts: 1,925 of them, 495.02 MiB, which are to be replaced
by Lean definitions that compute them ([tables/README.md](../tables/README.md), first paragraph). `tables/EXCLUDED.csv` lists each with its size,
the generator its header names, and the reason it was classed as generated; "generator unknown" means the
header names none (1,878 of the 1,925), so the module cannot yet be reproduced from this repository. A
module that imports one does not build from a fresh clone; "closed given that module" (sections 4 and 11)
means a theorem has no hypotheses in its source text but its proof imports such a module, so it holds
only once that module is supplied.

**File names.** Paths are relative to `src/`. `…` before a file name stands for
`Uniform2754TransportBottomDriverOuter`. A bare `:line` refers to a file cited just before it; in section 1 it is
`Uniform2754FinalMessages21.lean` unless the same item names another file. Some names are
shortened to their last part: `Evaluate`, `Bound`, `Aggregate`, `Cache`, `Lazy`, `Leaf`, `Construction`
(section 2) are `Uniform2754ImagesKept<name>.lean`; Fit.lean, Split.lean, `Batched`, `Budget` (section 4)
are `Uniform2754ChainPhysicalInvoice<name>.lean`; Residual is `Uniform2754OutsideTripleResidual.lean`,
WindowTotal `Uniform2754OutsideTripleWindowTotal.lean`, FinalRun21 `Uniform2754FinalRun21.lean`,
ChainDetailedLedger `Uniform2754ChainDetailedLedger.lean`, and Contest `Alias29ColumnContest.lean`.

**Which commit.** The page describes `src/` on `main` at `eb83fbfdf` (24 December 2026), current when this
block was written; every `file:line` refers to `src/` there. The other hashes on the page (`667472ba4`,
`94633bc63`, `2789cd87e`, `390f024d4`, `8d2712215`, `94e5b0db`) record when parts of it were read; `src/` is
identical at all of them and at `eb83fbfdf` (`git diff` of `src/` empty, checked when this block was
written). Amended 24 Dec: `src/` has changed twice since `eb83fbfdf`, by the pin change (`3c5b91943`:
`Uniform2754FinalReceipts21.lean`, `…OuterPhysicalKeptMeasured.lean`) and the consistency patch (`ed8ba760c`:
`…OuterMeterActual.lean`, `…OuterService{Active,Answered,Finish,Replay}.lean`); the citations into those seven
files in sections 3, 5, 6 and 14 were re-read at `d4107b58d` (`src/` identical to `af113672f`) and corrected.
Citations into other files still refer to `eb83fbfdf`, where those files are unchanged.

**Terms.** Lean names and project words that the page uses before it explains them (the price inputs,
`Service`, run key, failure class, `keep` and `award`, `Fits` and `gain`, the bills, the routes, the target
sets) are defined in [GLOSSARY.md](GLOSSARY.md), group "Top of the chain", in the order the page meets them.
Words used in two senses on this page: `receipts` (the hypothesis, sections 1 and 3) versus "per-band
receipts" (a supplier in the section 4 table); `terminal` (a price line) versus the `terminal` field of
`Events` (section 6); "row" (an answer table `Rows`, sections 3 and 6) versus a price-table row (section 4);
`Fresh.combined` versus `Services.combined` (section 6); `Expense.charge` versus `Stopped` `charge`
(section 3); `hi` (the query-range binder, section 1) versus the deep bill in `Screened lo hi` (section 4);
`three` (the top input) versus the `three` field of `Inputs` (section 4).

## 1. The statement

> *Superseded interface:* the per-key `receipts` interface described in this section is superseded by the decision recorded in section 10 (a global interface, averaged over keys), which is not yet on `main`.

`fundedMessages21` (`Uniform2754FinalMessages21.lean:71`), in the namespace
`Short2755.Primary.RootGame.Alias29.External.Strong2754.JointServices.KeptNet`, with section
variables `E` (:27) and `Q` (:28), `z : Service` and `opponent : Adversary Kept.size` (:49). Its conclusion (:89-90):

    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤ ENNReal.ofReal (Q · (1/2^127))

Here `z : Service` is an abstract service with fields `key`, `localRun`, `check` (section 7), and
`InstallGame.wins Q` is the event "won, with at most `Q` hash calls", `r.1 = true ∧ r.2 ≤ Q`
(`Uniform2754FinalGame21.lean:23`; section 8).
`experiment` is this project's restatement, over Lean programs, of the competition game `Submission.game` (`ShrincsGolf/Security.lean:88`; only the seven `src/ShrincsGolf*` modules are vendored) (`Alias29ColumnContest.lean:76`; the
game itself at :67). The bound is for one fixed `opponent` and one `Q`; the field
`Submission.Security` (`ShrincsGolf/Statements.lean:55`) quantifies over all adversaries and all `Q ≥ 1`.

Its hypotheses, by binder name and group:

- **Numeric price inputs and caps** (:76-83): `high`, `choose : Reentry.Ordinary2754.Guide`, `four`,
  `three`, `other`, `cap1 : d1 ≤ 2731`, `cap2 : … ≤ 4980`, `pool : d1 + … ≤ 5,765.18678`. Closed facts about constants;
  none mentions `z`. `d1`, `fourPrice`, `threePrice`, `residualPrice` are implicit rationals (:76), the figures in μG:
  `high` bounds the deep bill by `d1` (:77), `four`, `three`, `other` bound three table costs by the other three (:79-81),
  and `choose` is the `Guide` (a selection function; glossary) that `four` is stated for.
  In price-line terms (section 4): `high` is deep, `four` is retained (warm + terminal), `three` is the triple line,
  `other` is complete + gap + late + 9.199 μG of edge; the bills and target sets are in the glossary. Status: checklist 2.4.2, "price inputs at the top"; the join to the fit theorems: section 4.
- **Query range** (:84): `low : 3 ≤ Q`, `hi : Q-2 ≤ 2^127`.
- **`okRun : ∀ k, LocalMatches z k`** (:88). `LocalMatches` is at
  `Uniform2754ImagesKeptLazy.lean:106`.
- **`exec`** (:75): for every run key and `e r H`, a `Fresh.Kept.Execution`
  (`…PhysicalKeptExecution.lean:51`), over the caller's own `dist : RunKey z opponent → Law E` (:72),
  `basis : … → Physical.Basis` (:73; `…Tier.lean:29`) and `dispatch : … → Dispatch Q` (:74;
  `…MeterDispatch.lean:33`).
- **`receipts`** (:85-87): for every key `k` in the support of `original (runDomain z opponent)`
  with `usable (fixedFailures z opponent k)`, a `Fresh.Kept.Evidence` (structure at
  `Uniform2754FinalReceipts21.lean:47`) whose amount is `Pr[InstallGame.wins Q | refreshedTrial z opponent (saltPositions z opponent) k]`.
- **Game-side objects** (definitions, not hypotheses, but they fix what the receipts are about):
  `candidateRun` (`Uniform2754FinalRun21.lean:50`), `runDomain` (:52), `RunKey`
  (`Uniform2754FinalCanonical21.lean:67`), `canonicalTrial` (:69), `refreshedTrial`
  (`Uniform2754FinalFixed21.lean:57`), `fixedFailures` (:79).

The proof is one line: `fundedResampled21` (`Uniform2754FinalFixed21.lean:83`), which runs through
`fundedGuide21` (`Uniform2754FinalGuide21.lean:51`) and `fundedRun21`
(`Uniform2754FinalRun21.lean:55`) down to `underAverage` (`Uniform2754FinalAveraged.lean:44`).
Nothing on `main` calls `fundedMessages21`.

## 2. What is proved without any hypothesis about the candidate's verification

These hold for every `check` and every `key` field of `z`:

- `InstallGame.eager` (`Uniform2754FinalGame21.lean:28`): for a table domain containing the game's
  footprint, the win probability of `experiment` equals the mean over secret keys and uniform tables
  of the fixed-table win chance. The lazy-to-eager table step.
- `experimentBound` (`Uniform2754FinalEager21.lean:97`): from `okRun` and `cover` (game domain
  inside `D`, met by `runDomain` by definition), the win probability is at most 2^-132 plus
  `biasFactor` times the mean over keys of an ideal packet quantity. Uses `excludedMean` (:60).
- `refreshedMean` (`Uniform2754FinalFixed21.lean:60`): an equality turning that mean over keys into
  the mean over `original (runDomain z opponent)` of the win probability of `refreshedTrial`.
- `renew_mean` (`Uniform2754FinalResample21.lean:18`): resampling the placed table entries (`renew`,
  :15) leaves the mean win over the table draw unchanged. It equates means only, not per-key
  probabilities.
- Cost theorems on `Kept.programs` (files `Uniform2754ImagesKept*.lean`): `low` (`Evaluate`:18,
  sign makes at least one call), `sign_bound` (`Bound`:35), `paid_moment` and `paid_tail`
  (`Aggregate`:31, :40), `tail_of_links` (`Cache`:102), `local_tail` (`Lazy`:113), and the
  unconditional `root_fee` (`Lazy`:93), `lazy_cost` (`Lazy`:45), `leafCalls` (`Leaf`:48),
  `leaves_paid` and `root_exact` (`Construction`:48, :61), `prep_cost` (`Cache`:46). Each bounds a
  hash-call count; none speaks of the value keygen, sign or verify returns.

So everything after `refreshedMean` is a bound on one mean of observed win probabilities, and
`receipts` is what supplies it.

## 3. What each hypothesis carries

> *Superseded interface:* the per-key `receipts` interface described in this section is superseded by the decision recorded in section 10 (a global interface, averaged over keys), which is not yet on `main`.

| hypothesis | what it constrains | producer on `main` | where its content would have to come from |
|---|---|---|---|
| `high`, `four`, `three`, `other`, `choose`, `cap1`, `cap2`, `pool` | numeric constants of the price sheet | none for `high`, `four`, `other`; near suppliers only (checklist 2.4.2); the `three` chain on `main` lands in `fit`/`liveFit`, not in this `three` input (checklist 2.1.3); `complete` and `incomplete` likewise land in the `Inputs` of the fit theorems (`incomplete` at the batched target only; checklist 2.1.4, 2.1.5) | finite computations: evaluations of the table costs and the glue lemmas listed in 2.4.2; the join to the fit theorems: section 4 |
| `low`, `hi` | the query range | none needed: the caller's `Q` | no outer certificate for `candidateRun z` exists on `main`; for `Q > 2^127` the bound is at least 1 and holds trivially, but `Q ∈ {1, 2}` needs a keygen call floor (section 8) |
| `okRun` | `z.localRun` only: call counts at most the model search's, and the retry flag equal to the model's | none; consumed only | a concrete `z` and a proof for it (checklist 2.2.6, 2.4.2) |
| `exec` | per key, a choice of `sk`, `oracle`, `keep` with `valid` and `compare` (`…PhysicalKeptExecution.lean:55-65`) | none; trivially inhabited with `keep := fun _ => False`, since `keep` sits in the premise of both; but then `receipts` carries everything (below) | must be built from the evidence's own `seed`, `data`, `keep` (`Uniform2754FinalReceipts21.lean:50-52`), to which the pins `hs`, `ho`, `hk` (:53-58; since 24 Dec only for `b` in the support of `SF` and `H` in the support of `ST`, section 14.3) tie it |
| `receipts` | per usable key: observed win of `refreshedTrial` at most the kept physical award plus a charge | none; `Slots.Receipts` (`Uniform2754TransportBottomDriverOuterPhysicalReceipts.lean:33`) is constructed nowhere | the coupling between the candidate's game and the dispatch world (section 5 below): the reduction |
| `dist`, `basis`, `dispatch` | the physical side's data | free parameters; so are the type `E` and its `Fintype` instance (section variable, `Uniform2754FinalMessages21.lean:27`) | chosen together with `exec` and `receipts`, per opponent and `Q` |

The receipts' content: `Evidence.paid` (`Uniform2754FinalReceipts21.lean:64`) is a
`Receipts μ amount kept` with `kept` the raw average of `award` (`…PhysicalKeptMeasured.lean:53`).
`Receipts` has `game : amount ≤ E_baseline[actual]` (:37), `remains : E_baseline[clean] ≤ kept`
(:38), `classified` (:40) and the pointwise `covers` (:41). `baseline` (`Uniform2754TransportBottomDriverOuterPhysicalPair.lean:45`)
is `together μ (counting (Fin q → Ans))`: an index drawn from `μ` and an independent uniform answer
vector. `transport` (`…PhysicalReceipts.lean:42`) concludes `amount ≤ kept + ofReal (charge q)`. The
index type `I` and law `μ` are existential fields of `Evidence`
(`Uniform2754FinalReceipts21.lean:59-62`), so `game` alone is trivially satisfiable; the constraint
is that one baseline law carries `game`, `covers`, `remains` and `classified` together.

**The charge.** `transport` sits in namespace `JointServices.Expense`, so its `charge` is
`Expense.charge` (`Uniform2754TransportBottomDriverOuterPhysicalExpense.lean:35`),
`charge q = (7q + q(q−1)/2 · rootRate) · atom` with `atom = 1/2^256` (:29); the other `charge` in
scope (`open Stopped`, `Alias29ColumnStopped.lean:26`) takes five arguments and cannot fit.
`charge_fit` (:36) gives `charge q ≤ q · 8251/1000 · atom` for `q ≤ 2^127`; here `q = Q−2`, in range
by `hi`. The import lines take `…PhysicalReceipts` to `…PhysicalExpense` through ten files (`Pair`
to `Prefix`): confirmed by imports, not by a build.

**A trivial `exec`.** `award` (`…PhysicalKeptMeasured.lean:53-54`) is `flag (wins … ∧ keep e r T u)`
with `flag p = if p then 1 else 0` in `ℚ` (`Uniform2754TransportBottomDriverResample.lean:35`), so
`flag False = 0`. With `exec.keep` always `False`, `hk` (`Uniform2754FinalReceipts21.lean:57-58`)
makes the evidence's `keep e r U` false on every row `Fresh.combined b H` (`…Frames.lean:37`, namespace
`Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh`:
`fun m r => (b ((r,m), H (r,m))).toFin`) with `b` in the support of `SF` and `H` in the support of `ST`.
Before 24 Dec `hk` quantified over every `b : FibTab`, and every row has the form `Fresh.combined b H`:
`Rows` is `Message → Salt → Answer` (`Uniform2754TransportBottomDriverOuterRetry.lean:23`)
and `FibTab` is the plain function type `(Salt × Message) × Option Answer → BitVec 256`
(`Alias29ColumnDraws.lean:21`), so for a row `u` take `b` constant in its last argument,
`b ((r,m), _) = BitVec.ofFin (u m r)`; then `Fresh.combined b H = u` pointwise, by reading (that it
closes by `rfl` is not checked in Lean). Amended 24 Dec: since the pin change (`3c5b91943`) such a `b` need
not lie in the support, so `award` is known to be 0 only on rows `combined b H` over the support. `kept` is
still 0: it averages `award` over all of `Rows` (`rawAverage`, `…PhysicalRaw.lean:43-45`) through `umean`
(`Match_CodeWBase.lean:118`, the sum over the type divided by its cardinality), and `raw_ev`
(`Uniform2754TransportBottomDriverOuterRawLaw.lean:52-55`) states that for a non-negative `f` this mean equals the
expected value of `f (combined fib H)` under `joined dec` (:28-29: `fib` drawn from `SF dec`, then `H` from
`ST dec`). That expected value is 0 when `f` vanishes on support rows, so no premise that the support rows
cover `Rows` is needed (by reading; `charge_raw`, `…PhysicalRaw.lean:46-65`, uses `raw_ev` this way).
`receipts` then asks each usable key for an observed win of at most about `charge (Q−2)`, of order
`Q · 2^-256`. A trivial `exec` is allowed; it moves the whole burden into `receipts`.

## 4. The join to the price inequalities

The price inequalities of checklist 2.1 land in a second price system, `Inputs` and `fit`
(`Uniform2754ChainPhysicalInvoiceFit.lean:12`, :19), with `liveFit` (:28) at `Prices.targets` and
`batchedFit` (`Uniform2754ChainPhysicalInvoiceBatched.lean:35`) at `batchedTargets` (:11-15). By reading (grep of
`src/` at `8d2712215`, nothing built); totals are exact fractions of the source literals.

- **No bridge.** No theorem on `main` goes from `Inputs`, `fit`, `liveFit` or `batchedFit` to the top's
  price inputs, or back. `fit` is called only by `liveFit`, `batchedFit`, `mixedFit`, `factoredFit`,
  which have no callers; no term of type `Inputs` is constructed. `pay2753` and `target2753`
  (`Uniform2753Budget.lean:19`, :26) also take `Inputs`, bypass `fit` (they build `Screened` and the pool
  bound directly) and have no callers outside that file.
- **Where they meet.** Both bound the same `smallBill deepRate` and take the same `largeBill (during
  deepRate) ≤ hi/10^6` (Fit.lean:20; `high`, `Uniform2754FinalRun21.lean:60`). Both build
  `ClosedHigh.Screened lo hi` (`Uniform2754Remaining.lean:16`), `fit` with `lo = p.total`
  (`physicalLow`, `Uniform2754ChainPhysicalInvoiceSplit.lean:40`), `fundedRun21` with `lo = four+three+other+0.123`
  (:76-81), and both yield the pair `Fits room` (`Uniform2754Ledger.lean:21`), `0 ≤ room + gain`
  that `underAverage` consumes (`Uniform2754FinalAveraged.lean:44`).
- **Line by line** (batched targets; exact fractions of the literals in `Uniform2754ChainPhysicalInvoiceBudget.lean:44-45`
  and Batched:9-21). `four` + 0.123 is the retained line: `four26` (`Uniform2754OrdinaryHistoryProbePickFundedLedger.lean:57`)
  gives `tableCost actualFour ≤ (four + 0.123)/10^6`, and `retained_exact` (`Uniform2754FinalLoads21.lean:13`) equates
  that cost with `Σ retainedAt / 10^6`, the left side of `Inputs.retained` (Fit.lean:17), so `four` = warm + terminal
  = 951.624 + 117.578906 = 1,069.202906. This is a booking correspondence only: in Lean the link runs posted →
  actual (`four26` is a one-way `≤`, then `retained_exact`), so a bound on `Σ retainedAt` does not give `four`
  (finding a, section 15). `three` is the triple line, 1,870.230649: `physicalThree` and `tripleRows` use
  the same `shape j 3` rows (`Uniform2754OutsideTripleResidual.lean:10-14`, `Uniform2754ChainPhysicalInvoiceSplit.lean:10`;
  no equality lemma on `main`, inferred from the definitions); `physicalThree` also zeroes loads ≤ 2 and rows
  outside `inRange` (Residual:10-12) and `tripleRows` has no such guards, so the two agree only if
  `occurrenceCost` already vanishes there, which was not checked. `other` is complete + gap + late + 9.199 = 2,037.878258:
  `residualSplit` (`Uniform2754OutsideTripleResidualSplit.lean:93`) splits `totalResidual` into minor + long + gap +
  edge, and `edgeSplit` / `edgeBound` (`Uniform2754OutsideTripleEdgePrice.lean:81`, :107) give edge = edge row 0 +
  `Edge.late` ≤ 9.199 μG + `Edge.late` (given the excluded `Uniform2754OutsideTripleEdgeTable`, `tables/EXCLUDED.csv:458`); minor + long against `otherRows` and gap against `gapRows` are the same row
  families (Split.lean:11-13), equality not stated (inferred). Sum: 1,069.202906 + 1,870.230649 + 2,037.878258 + 0.123
  = 4,977.434813 = `batchedTargets.total` (Budget:32-33). Lean ties only `three` + `other` as a whole: both sides bound
  `tableCost otherLayers` through `outsideSigned` (`Uniform2754FinalBalance21.lean:22`), via `actualSplit` in
  `combinedLedger` (`Uniform2754FinalBoard21.lean:19`) and via `invoice` (`Uniform2754ChainPhysicalInvoice.lean:49`).
  The per-line equalities are stated as lemmas on `main` (`Uniform2754LightTriplePrice.lean:25`,
  `Uniform2754LightCompletePrice.lean:12`, `Uniform2754LightIncompletePrice.lean:26`, `Uniform2754LightNetIdentity.lean:13`;
  `tripleRows_actual` compiled on `bramcohen/amine` in the 23 Dec series build and again on 24 Dec,
  checklist 2.1.3; no build of the other three is recorded here):
  `tripleRows_actual` (`totalCost tripleRows = actualThree * 10^6`), `completeRows_actual`
  (`totalCost otherRows = (outsideMinor + outsideLong) * 10^6`), `gapRows_actual`
  (`totalCost gapRows = outsideGap * 10^6`), and `netIdentity`
  (`tableCost otherLayers * 10^6 = totalCost tripleRows + totalCost otherRows + totalCost gapRows + outsideEdge * 10^6`).
  So the two splits are the same bill line by line, with equality; each price field is an upper bound on an exact line.
- **Same step.** `physicalLow` (Split.lean:40) concludes `smallBill deepRate ≤ p.total/10^6`, exactly the `ordinary`
  step `fundedRun21` builds from `four`, `three`, `other` (FinalRun21:75-79). So on the single-hypothesis form the price
  side of the top is `batchedFit` applied to a term of `Inputs batchedTargets` and the deep bound; no such term is
  constructed on `main`.
- **Two routes to `Fits`.** `replayFits Policy.route21` (`Uniform2754ReplayLedger.lean:9-13`; FinalRun21:82):
  lo ≤ 4,980, hi ≤ 2,731, and `Fits` at room 5,385.27079 − 151/138·(lo + hi) + (14,068.57192 − direct) − gain. The
  pool lo + hi ≤ 5,765.18678 (FinalRun21:66) is the break-even of 0 ≤ room + gain at direct = 13,145.55862, that is
  (19,453.84271 − 13,145.55862)·138/151 = 5,765.186784 rounded down (unreduced form at
  `Uniform2754FinalJoined21.lean:38`), closed at FinalRun21:98; it is not an independent constraint. `checkedFits`
  (`Uniform2754SmallPanelChecked.lean:14`) via `pooledBoth` (`Uniform2754ChainDetailedLedger.lean:52`),
  the route of `fit`: hi ≤ 2,732.58277, lo + hi ≤ 6,237.8397285, no cap on lo. Same ledger and budget
  (19,453.84271); they differ in the caps above and in the certificate for the direct-table charge, 13,145.55862
  (`Policy.sevenPrice`, `Uniform2754ReplaySeven.lean:37`) against `S9.ceiling` (ChainDetailedLedger:34).
  The replay prices the loads it replays by `fullEarlyPrice` and every other load by `literalPrice`
  (`Uniform2754ReplaySet.lean:16-17`; index i is load i + 1, :10-12). Steps on `main` (read 24 Dec): `three`
  (indices 16 to 18, loads 17 to 19; `Uniform2754ReplayThree.lean:9`, :24) 13,851.75886; `four` (+ load 16)
  13,655.59566; `five` (+ load 20) 13,463.56143; `six` (+ load 15) 13,304.22707; `seven` (+ load 21) 13,145.55862
  (ReplaySeven:38); the `true` lane is 31,078.74138 throughout. No replay of further loads is on `main`. The store
  route's `Checks store` (`allPages`, `Uniform2754SmallPanelComplete.lean:51`) is built from page checks for loads
  2 to 28 (`completeLoads`, `Uniform2754SmallPanelActive.lean:20-34`).
  24 Dec, by an exact evaluation of the replay price outside Lean, validated against the five replay bounds on
  `main` to their fifth-decimal rounding: needed beyond the seven replayed loads, 246.449 (13,145.55862 − 246.449
  = 12,899.11, the direct at which `replayFits` admits the batched lo + hi = 5,990.416813); savings from replaying
  load 22: 122.772, load 14: 117.085, load 23: 89.260; loads 14, 22, 23 together give 12,816.441 against the
  12,899.11 the larger pool needs. Replaying all 28 loads would give 12,509.57. Certificate families for loads 14,
  22, 23 (indices 13, 21, 22) are on `main` (`Uniform2754ReplayTen`, `Uniform2754ReplayVerified23` and the rest). 24 Dec, preview
  build (single modules compiled against the closure of the top at `main` plus the branch; not the isolated
  hash-traced build): all three families compile, with `ReplayEight`, `ReplayNine`, `ReplayTen` (the ten-load
  direct price at most 12,816.44148, by `decide +kernel`) and `ReplayVerified14` / `22` / `23`
  (`Policy.route23`), on the three standard axioms. The pool on this route is
  138/151 · (19,453.84271 − 12,816.44148) = 6,065.969; the batched lo + hi = 5,990.416813 fits with 75.5525;
  the cap lo ≤ 4,980 is met with 2.565187. That cap is a loose literal: the inequality in `Ledger2754.flexible` that consumes it is the mean limit of 40,000 and admits lo ≤ 21163192239/3775000 = 5,606.1436 (three independent readings, 24 Dec); `screenedFitsWide` and `replayFitsWide` with lo ≤ 5,000 are written on `bramcohen/amine` and compile in preview. This matters because the booked `warm` 951.624 is a forecast of 16 Dec with no proof; the only proof of the same quantity closes at 958.920 (branch `bramcohen/w7-warm-midpoint`), under `Current`, which fails on the installed sources until the warm rate repair (checklist C5) is integrated; it is warm only, and the terminal sum is separately open (checklist C4). That figure puts lo at 4,984.730813 and leaves 68.2565 in the ten-load pool. Seventeen consumer modules carrying this to the `Messages` level and
  to the two candidate-security joins (`fundedMessages21Ten`, `candidateSecurityMachineTen` and the rest) compiled
  in the same preview build, standard axioms only, and are now on `main` (`Uniform2754FinalMessages21Ten.lean:60`,
  `Uniform2754FinalCandidateSecureMachineTen.lean:95`). This is the route chosen for the top; it needs one excluded
  module (`Uniform2754FullPrice`, 9,808 bytes) and not the store route. Measured per stage module (Darwin,
  one thread): unsplit 348 to 407 s at 8.3 to 8.7 GiB footprint; split in four, 102 to 162 s at 3.5 to 4.0 GiB
  per quarter. Still to do: an isolated build, and `FullPrice` as a committed table (it is excluded, `tables/EXCLUDED.csv:438`).
- **The totals.** Older targets: 4,600.169605 + 1,011.982 = 5,612.151605, inside the route21 pool by
  153.035175. Batched (`batchedDeep`, Batched:21): 4,977.434813 + 1,012.982 = 5,990.416813, over the
  route21 pool by 225.230033, inside the `pooledBoth` pool by 247.4229155. So `fundedMessages21` as stated
  on `main` can be instantiated only at the older figures; the margins quoted elsewhere (`batchedReserve`,
  Batched:23, = 6,237.8397285 − 4,977.435 − 1,012.982 = 247.4227285 against the total rounded up to a
  thousandth, which `batchedRoom`, :27-31, proves non-negative; the [CHAIN_PLAN.md](CHAIN_PLAN.md) gap sheet,
  and row A3 of the checklist's risk table) are against the 6,237.84 pool. The statement just made is about the
  top as stated (replay route). `main` does have the store route as a theorem: `allPagesFit`
  (`Uniform2754SmallPanelComplete.lean:53`), whose only hypotheses are `Screened lo hi`, hi ≤ 2,732.58277 and
  lo + hi ≤ 6,237.8397285 (no cap on lo), gives the same `Ledger2754.Fits` and 0 ≤ room + `Draw2754.gain` (:56);
  5,990.416813 is inside it by 247.4229155. The top restated on it is now on `main` as `fundedMessages21Pooled` (`Uniform2754FinalMessages21Pooled.lean:59`); the route21 lines it replaces are at FinalRun21:82 and :98,
  and the caps at FinalRun21:65-66, repeated at `Uniform2754FinalGuide21.lean:61-62`, `…FinalFixed21.lean:94-95`
  and `…FinalMessages21.lean:82-83`. Its cost is the closure (excluded store, data and mean tables; Cost below),
  not mathematics.
- **The rebased variant is small.** In the proof body of `fundedRun21` only lines 82 (`replayFits`) and 98
  (`linarith only [pool]`) are route-specific; the statement's `cap1`, `cap2` and `pool` (:65-66) are route21's
  too. The variant, `Screened lo hi` with the two `pooledBoth`
  caps and `room` from `allPagesFit`, is written (UNTESTED) as `fundedRunPooled21`, `fundedGuidePooled21`
  and `fundedResampledPooled21` on the public branch `bramcohen/amine-s1-RunPooled21`; not on `main`,
  not carried up to `Messages` ([SKELETON.md](SKELETON.md):835-841).
  A second form, which takes the price side as the single hypothesis
  `fit : ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain` and carries it to the `Messages` level and
  to the corollary of section 8 (`fundedGlobalFit21`, `fundedMessagesGlobalFit21`, `candidateSecurityFit`),
  with one wrapper per route supplying `fit` (`fit_route21`, `fit_pooled`; only the latter imports the
  store route), is on `main` (`candidateSecurityFit`, `Uniform2754FinalCandidateSecureFit.lean:86`; marked UNTESTED).
  On `main` the join `candidateSecurityBatched` (`src/Uniform2754FinalCandidateSecureBatched.lean:67`) supplies that `fit` by `batchedFit` and concludes `Submission.Security`; its hypotheses are the price
  side, `h : Inputs batchedTargets` and `deep : largeBill (during deepRate) ≤ batchedDeep/10^6`, and the
  reduction side, `okRun`, `kg` (keygen floor), `coupling`, and `hout` / `hcalls` for a chosen layout and image.
  No build recorded here.
  24 Dec: the Pooled chain (pool lo + d1 ≤ 6,237.8397285 via `Small.Panel.allPagesFit`) is on `main`
  (`fundedMessages21Pooled`, `Uniform2754FinalMessages21Pooled.lean:59`); isolated confirmation pending. Kept as the fallback to the ten-load replay route above.
- **Cost.** The namespace `ChainDetailed.S9` is public (`Uniform2754ChainDetailedFinish.lean:3`), but `S9.ceiling`
  and `Mean.ceiling` (used at ChainDetailedLedger:9, :44) are not defined in public `src/`. `Uniform2754ChainDetailedMatch.lean:2-3`
  imports the excluded `Uniform2754ChainDetailedData` and `Uniform2754ChainCompactStoreRoot`
  (`tables/EXCLUDED.csv:279`, :277; generator unknown), and `batchedFit`'s import closure reaches 71
  excluded modules beyond the top's, among them `Uniform2754ChainCompactStore1`–`10` (:267-276). So this route
  does not build from a fresh clone today; nor does the top, whose own closure already reaches about
  300 modules listed in `tables/EXCLUDED.csv` (an import scan, not a build).

**Price items, highest theorem on `main`** (read 24 December, nothing built). The first four rows are the top's
inputs, the rest the fields of `Inputs` plus deep. "Reaches the top": a call chain on `main` into `fundedMessages21`.
Basis: *read* in source, *from checklist* (not re-read), *inferred*, *not read*.

| Item | Highest theorem (file:line) | Concludes | Booked | Open hypotheses | Reaches top | Basis |
|---|---|---|---|---|---|---|
| `high` | many in form, e.g. `repriced` (`Uniform2754HighSourceJointLedger.lean:74`); the 1,968.1 is `restoredQuote` / `sharedQuote` (`Uniform2754ChainRepairGapClipQuoted.lean:34`, `Uniform2754ChainRepairGapPoolLedger.lean:49`) | 1,361 to 1,968.1 μG; none reaches 1,012.982 | 1,012.982 | `repriced`: a free `extra` and the per-(k, i) families `early`, `joint`, `late`, `corr`, in one theorem; the quote theorems also take `gap` and `complete` (checklist 2.1.6) | no | read |
| `four` | none in the posted form on `main` (`collectBill`, `Uniform2754OrdinaryHistoryProbePickBandsFinal.lean:30`, has no figure; a named supplier from per-band receipts, `posted_le_of_bands`, is on `main`, `Uniform2754ChainBandsPosted.lean:13`); downstream `ChainRim.retained` (`Uniform2754ChainRimLedger.lean:54`) | `Σ retainedAt ≤ retainedPrice Y E` | 1,069.202906 | none of its own: `Direct` is closed for `Y = candidate` (`PackedRow.validated`, `Uniform2754ChainRimAges.lean:644`), given the module it imports, `Uniform2754ChainRimGuide` (`tables/EXCLUDED.csv:364`, generator unknown), and `Due` by `Radius.tenDue` / `prunedDue`; open: a figure for `retainedPrice` and the posted-level glue (checklist 2.1.2) | no | read |
| `three` | `creditDuplicates` (`Uniform2754FinalBoard21.lean:12`), no callers | `actualThree ≤ (ordered − credit)/10^6` | 1,870.230649 | a `totalOrdered` price; `credit ≤ rebate` | no | read |
| `other` | `commonResidual` (`Uniform2754OutsideTripleInteriorApply.lean:54`); `Repair.Interior.checked` (`Uniform2754OutsideTripleInteriorActual.lean:132`) states no hypotheses but imports a module not in `src/` (below) | `totalResidual ≤` projected + edge | 2,037.878258 | `CommonQuote` for every interior cell; for `checked`, the missing module, a value for `outsideEdge`, and the identification of `totalResidual` with this input | no | read |
| three (field) | `byGrid` (`Uniform2754ChainThreeGrid.lean:184`) | `totalCost tripleRows ≤` 1,870.230649 | 1,870.230649 | per-row `cap` and overrun `bound` for chosen `Menus`, `Caps` | no | read |
| complete | `complete` (`Uniform2754CompleteInvoice.lean:77`) | ≤ 376.549258 | 376.549258 | `∀ i, ∃ ticks, Paid i ticks` | no | read |
| gap | `checkedInvoice` (`Uniform2754IncompleteD1CellCheck.lean:52`) | ≤ 508.13 | 508.13 (482 in `Prices.targets`) | `book : hasPrices`, per-cell `CellCheck` | no | read |
| late | `weightedLate` (`Uniform2754ChainLateProofDpWeightedClose.lean:12`) | `Edge.late * 10^6 ≤` 1,144 | 1,144 | `d` (pooled direct ≤ 723609753) and `inc` (pooled incomplete ≤ 384789314); the projected piece comes from the uncommitted module it imports. Split in checklist 2.1.1 as O3 (direct recurrence, loads 7 to 28) plus glue (O4, O5) and two generated modules not committed (O1, O2); `weightedLateClosed` is written without hypotheses on a public branch, unverified; the O5 piece `weightedIncompleteClosed` is on `main` (`Uniform2754ChainLateProofDpIncompleteClosed.lean:22`; no build recorded here) | no | read (the two hypotheses); the O1 to O5 split from checklist |
| warm | `withFinal` (`Uniform2754ChainWarmProofTraceLimited.lean:185`), joint with terminal, no callers; `Tight.invoice` (`Uniform2754ChainWarmProofInvoice.lean:60`) is superseded (its load-3 cap is below the only named load-3 witness, `Bulk.loadThree`; `fastWitness`, `Uniform2754ChainWarmProofTraceReady.lean:46`, builds witnesses from further hypotheses) | `Σ retainedAt ≤ charge D K (bill …) + dutyPrice E` + 0.123 | 951.624 (a target, Batched:14; no theorem on `main` concludes it; `Tight.invoice`, conditional and superseded, concludes 920.097) | `now : Current` (no producer; by reading, false for the unpatched sources), a numeric evaluation of `charge`'s sum; `Due` and `Correct grid` are proved. The `Radius.retain` route (`Uniform2754ChainRadiusProofTenBudget.lean:41`) takes no `Current`: open there is a numeric bound of `directPrice …` (checklist 2.1.2) | no | read; the 958.920 proof on a branch from checklist |
| terminal | `Radius.allocation` (`Uniform2754ChainRadiusProofTenBudget.lean:32`), no callers; enters the warm line as `dutyPrice E` (`Uniform2754ChainRimForecast.lean:37`) | `dutyPrice chargedDeck ≤` 117.578906 | 117.578906 | `cost` (per-row charge ≤ `q i`) and `budget` (`Σ q ≤` target); `cost` is reflexive at `q := rowCharge`, so one numeric fact: Σ over loads 3 to 28 of `rowCharge i` ≤ 117.578906, undischarged | no | read |
| deep | same expression as `high` | as `high` | 1,012.982 (`batchedDeep`, Batched:21, which is 1,011.982 plus one μG for the ordered early cells, :20); 1,011.982 is the deep of `liveFit` (Fit:29), `target2753` (`Uniform2753Budget.lean:27`), `reserve2753` (:13), `factoredFit`, `mixedFit` and `room` (Budget:58), and is 0.00282 below the 17 Dec forecast 1,011.98482 (`docs/archive/Uniform2754GapSheetD1.md:13`) | as `high` | no | read (same suppliers and hypotheses as `high`) |

The hypothesis-free bounds on these quantities are finiteness guards, not prices: `actualResidualCeiling`
(`Uniform2754OutsideTripleActual.lean:10`, `totalResidual * 10^6` ≤ about 8·10^29), `residualNumber`
(`Uniform2754OutsideTripleTwoTotal.lean:56`, ≤ 3.8·10^31), `Window.Late.checked` (`Uniform2754OutsideTripleLateTotal.lean:61`,
`Edge.late * 10^6` ≤ about 7.5·10^29), and the `totalOrdered` bounds `checked` (`Uniform2754OutsideTripleFutureTotal.lean:72`, WindowTotal:110; about 2.0·10^29 and 2.4·10^29).
The one apparently hypothesis-free bound on `totalResidual` with a named ceiling, `Repair.Interior.checked`
(`Uniform2754OutsideTripleInteriorActual.lean:132`, `totalResidual ≤ physicalCeiling / 10^6 + outsideEdge`), imports
`Uniform2754OutsideTripleInteriorNumber`, which is not in public `src/` (`tables/EXCLUDED.csv:462`, generator unknown),
where `physicalCeiling` must be defined; `actualResidualCeiling` above is derived from it, so neither builds from a fresh clone.

## 5. The single link

The candidate world is the tuple (`z.key`, `z.check`, `opponent`, the secret key `k.1` of the run key).
The dispatch world is the tuple (its network's programs `x.c.pg`, public key `x.c.pk`, adversary
`x.c.adv`, and the seed `seed e r`). `Network.c` is a `Common sz` with free fields `pg`, `adv`,
`tp`, `pk`, `choice`, `fallback` (`Uniform2754TransportBottomDriverOuterServiceSpec.lean:33-39`),
and `Network.sz` is free too (`Uniform2754TransportBottomDriverOuterMeterNetwork.lean:34-36`).
`Dispatch.select` returns an arbitrary network for each table and mask (`…MeterDispatch.lean:34`).
`Network.Valid` (`Uniform2754TransportBottomDriverOuterMeterActual.lean:39-44`) has four fields.
`consistent` (:40-41) ties the execution's oracle (`Kept.Execution.oracle`, `…PhysicalKeptExecution.lean:53`,
pinned by `ho`, `Uniform2754FinalReceipts21.lean:55-56`, to `mergeH (data e r U) b H` for `b` and `H` in the
support) to the table `U`, on seen places and selected-region queries only: for every place `p` with
`x.seen budget U p` (`…OuterMeterStamp.lean:36`, an `actualMask`) and every query `q` in `selectedRegion`
of `p`'s layout (`Uniform2754TransportBottomDriverVacant.lean:15-16`), a query addressed to a cell returns
that cell's entry. Until 24 Dec (`ed8ba760c`) it was the global `Consistent`
(`Uniform2754TransportBottomDriverResolver.lean:23`: every query addressed to a cell returns that cell's
entry); section 14.2. `pk`, `floor` and `low` (:42-44) concern the network's programs `x.c.pg`
under that oracle: its keygen returns its own `pk` with at least 3 calls, and every sign makes at
least one. None of them relates the oracle or the programs to `z`. `success` (:36) runs the
dispatch's own programs against its own adversary. `Execution.sk` is pinned to the free `seed` by `hs`
(`Uniform2754FinalReceipts21.lean:53-54`, on the support), not to `k.1`.

So, by reading, the two worlds are related at exactly one place: the inequality
`amount ≤ kept + charge` that `receipts` asserts. Apart from that, `z` reaches the hypotheses only through query
footprints (`runDomain`, then `fixedFailures`) and through `z.localRun` in `okRun`.

**The degenerate check.** Take `check := fun _ _ _ _ => pure true` and a `key` that returns a fixed
public key without calls. An opponent that makes no signing queries and outputs any fresh message
with a buffer that `unpack` accepts (one exists: `recover`, `Uniform2754ImagesKeptBytes.lean:35`)
wins with probability close to 1, apart from the cutoff event (its empty signing log meets
`WithinLifetime log := log.length ≤ LIFETIME`, `ShrincsGolf/Security.lean:65`, with
`LIFETIME = 2^40`, `ShrincsGolf/Parameters.lean:36`). The conclusion says at most Q/2^127.
The theorem stays consistent: `okRun` does not see `check`, and `exec` sees `z` only through the
failure class, which a check with the same query pattern leaves unchanged; so the hypothesis that
cannot be met is `receipts` (jointly with `exec`), whose amount is now about 1, and for this `z` the
theorem is vacuous. For the real candidate, the point is that nothing in the theorem forces
`receipts` to carry verification: all of that content sits inside an unconstructed hypothesis.
Whoever constructs `receipts` supplies the coupling, the real install-game win under `k` dominated
by the dispatch awards. That is the reduction on this route. On the direct route it is Trace (12), line 2
(checklist 2.4.3).

## 6. Where the proved facts stop

From a read-only review, 24 December.

**The objects.** `Network` (`…MeterNetwork.lean:34`) has fields `sz`, `c`, `ss`, `fallback`,
`source`. `Network.Valid` (`…MeterActual.lean:39`): `consistent` (on seen places and selected-region queries), `pk`, `floor` (keygen makes at
least 3 calls), `low` (every sign at least 1). `Dispatch Q` (`…MeterDispatch.lean:33`) picks a network per table and mask;
`applyAt U` is at :41. `OutsideOK` (`…ServiceReplay.lean:56`) has fields `read` and `sign`.
`Certified` (`…ServiceFinish.lean:67`) is `Delivered` and, for every row, `Returned` and
`Faithful`. `Kept.Execution` (`…PhysicalKeptExecution.lean:51`) has `valid` (:55: a kept win
gives `(applyAt U).Valid`) and `compare` (:56-65: on coupled pairs that are untagged (`¬ x.tag`)
and `clear`, with a kept win, `OutsideOK` and `¬ Certified`). `clear` (`…PhysicalExecution.lean:54-58`)
says there is a usable failure class and every visited message has `trial … = 1`, a fixed-row
retry event. The unkept `Execution` (`…PhysicalExecution.lean:59`) carries the same two fields
without `keep`; `Dispatch.Inputs` (`…MeterProgram.lean:34`, :39-40) and `Dispatch.Retained`
(`…PhysicalRetained.lean:34`, with `keep`; built from `Kept.Execution` by `supply`) carry them with
`fee T d < 1` in place of `clear`.

**No producers.** No theorem on `main` concludes `Network.Valid`, `(applyAt U).Valid`, `OutsideOK`
or `¬ Certified` for any network. `Certified` is proved only positively, by `certify` (`…ServiceFinish.lean:71`, from `Delivered`)
and `clean` (:96, from `Coupled`, `Passed`, `OutsideOK` and `Services.combined c ss U d b < 1`).
`Services.combined` (`…ServiceJoint.lean:45`, namespace `Uniform2754.Compiler.Tape.Outer.Joint.Services`)
is a rational, a loss plus `1 − alive`; it is a different function from `Fresh.combined fib H`
(`…Frames.lean:37`) of sections 3 and 5, which builds a row. Every `Network`,
`Dispatch`, `Basis` or `Execution` term on `main` is a binder or a transform of one:
`Dispatch.fixed` (`…MeterRecord.lean:35`, from a network `v`), `plugged`
(`…PhysicalDispatch.lean:54`), `adapter` (:45), `substitute` (`…PhysicalControl.lean:37`),
`connect` (`…PhysicalLinked.lean:45`), `wired` (`…Wired.lean:43`). `Execution` appears only as the
binder `a : ∀ e r H, Execution p f v e r H` (for example `Uniform2754FinalReceipts21.lean:48`) and
is consumed by `supply` (`…PhysicalKeptExecution.lean:66`).

**The proved facts, and how high each goes.**

- Tree safety: `under_safe` (`Uniform2754TransportBottomDriverUnderCap.lean:30`) gives `Network.safe`
  (`…MeterNetwork.lean:61`) and `capped` / `payable` (`…MeterPayable.lean:41`, :43), for any
  network under `perm` and `fires` only. Openness: `opened` (`…ServiceOpen.lean:65`) and
  `open_region` (`Uniform2754TransportBottomDriverCoupling.lean:38`), with no further hypotheses.
- Matching: `history_match` (`Uniform2754TransportTapeKeys.lean:14`, under `Reads`) feeds
  `keeps_draw` (`Uniform2754TransportBottomDriverReplay.lean:16`) and `portion_safe`
  (`…ServiceSafe.lean:35`); none concludes an execution field. Budget: `joint_budget`
  (`…ServiceJoint.lean:46`): the summed mean of `Services.combined` over the accepted tables is at most
  their number times `cost x n`.

All of them meet the execution content at one structure, `Events` (`…ServiceBill.lean:56`) or its
tagged twin `SignalEvents` (`…ServiceSignal.lean:40`). The highest theorems that combine them,
`chargedBound` (`…ServiceBill.lean:82`), `signal_bound` (`…ServiceUnion.lean:38`) and `exact_pay` /
`signal_trim` (`…MeterTrim.lean:48`, :62), take one of these as a hypothesis. Their `outside` and
`terminal` fields are filled from execution data in two places: `recordOf` (`…MeterProgram.lean:48`),
where they are `(a.compare …).1` and `.2` (:71, :74) of a `Dispatch.Inputs`, and its kept twin
`keptRecord` (`…PhysicalRetained.lean:50`; :78, :81) of a `Dispatch.Retained`, the one the kept line
uses (`…PhysicalKept.lean:53`). The one other construction (`…MeterSavings.lean:44`) repackages an
existing `SignalEvents`. So the chain from proved facts reaches the `valid` and `compare` fields of
these carriers and stops there.

*An inference from reading, not checked in Lean:* `clean` derives `Certified` from `Coupled`,
`Passed`, `OutsideOK` and `Services.combined c ss T d b < 1` for any one `b : Table`, while
`compare` gives `OutsideOK` together with `¬ Certified` on coupled, untagged, clear rows with a
kept win at `W`. Such a win also gives `Passed` at `W` for the chunk's network `select R k`: `valid`
gives `(applyAt W).Valid`, `uncapped` (`…MeterActual.lean:45`) turns that and the win into `Passed`
for `applyAt W` (since 24 Dec the first conjunct of `Passed`, `…ServiceFinish.lean:36-41`, is `MenuConsistent`,
which `uncapped` takes from `Valid.consistent` by rewriting with `seen_same`, `…MeterStamp.lean:37`, at
:51-52), and `Dispatch.uniform` (`…MeterDispatch.lean:42`) gives `applyAt W = select R k`
for `W` in `chunk status R k`. `Dispatch.positive` (`…MeterActual.lean:64`) takes that equation as
its hypothesis `h`, and `recordOf` and `keptRecord` supply it from `uniform`. Together: on coupled,
untagged, clear rows with a kept win, `Services.combined c ss T d b ≥ 1` for every `b`; that is,
`compare` asserts there is no coupled clean win on such rows.

**Satisfiable, and not determined.** `Kept.Execution` is trivially inhabited (section 3). Whether
the unkept `Execution` or `Dispatch.Inputs` is satisfiable non-vacuously was not determined: they
are vacuous only if `wins` never holds for the chosen `sk` and `oracle`, which depends on the
adversary inside the network.

## 7. The program object and the submission

`candidateRun z = programs (engine (service z))` (`Uniform2754FinalRun21.lean:50`), for an abstract
`z : Service` (`Uniform2754ImagesKeptCache.lean:34`) with fields `key`, `localRun`, `check`.
`service` (:39) fixes `prepare := prep` (:32), the cached top-tree build, and copies `key` and
`check` unchanged; `engine` (`Uniform2754ImagesKeptMachine.lean:49`) and `programs`
(`Uniform2754ImagesKeptProgram.lean:52`) make keygen `z.key sk` unchanged (:53); sign one hash
query at `secretAt sk m`, then `z.prepare` (that is, `prep`), then `run` with 2^26 attempts and
budget 26 (`sign`, :44-47; `run`, :33-42): one query per attempt plus those of `z.localRun`, which
an attempt reaches through `enter` (`Uniform2754ImagesKeptMachine.lean:41-48`) and `attempt`
(`Uniform2754ImagesKeptCache.lean:42`) when `pick` succeeds and the place is not blocked; the
budget goes down only on a retry, and a skip uses up an attempt but no budget. Verify is `unpack`
(no query on failure), one hash query, then `z.check`, which may itself query (`verify`, :48-51). `candidateRun z : Programs Kept.size`
(`Programs` at `Alias29ColumnContest.lean:46`; `Kept.size = ⟨2754⟩`,
`Uniform2754ImagesKeptBytes.lean:10`), the type of `machinePrograms sub` (:49) when `sub.sizes` is
`Kept.size`. Nothing on `main` states an equation or a domination between them.

Free in the top theorem: `key` and `check` (no hypothesis constrains them) and, beyond
`LocalMatches`, `localRun`. There is no concrete `Service` term on `main`.

Three things are missing to reach a submission:

1. a concrete `z`: a `key`, a `localRun` mirroring the per-attempt work of the sign image, and a
   `check` mirroring verify;
2. `LocalMatches` for that `z`;
3. a link from `machinePrograms` of the submission to `candidateRun z`: the premises `hout` and
   `hcalls` of `security_of_ideal` (`Alias29ColumnContest.lean:563`), which turns
   `IdealSecure ideal` (:80) into `sub.Security`; `normalize` (`Alias29ColumnSecurity.lean:48`)
   rewrites the top's bound `ENNReal.ofReal ((Q·(1/2^127) : ℚ) : ℝ)` as `Q/2^SECURITY_BITS`
   (`SECURITY_BITS = 127`, `ShrincsGolf/Parameters.lean:40`). Section 8 gives the rest.

Status of item 3 for the old point and the candidates: checklist 2.4.2 (`okRun`) and section 3.

## 8. What a wrapper to `Submission.Security` needs

By reading; nothing here is built. The template is `Ledger.security`
(`Alias29ColumnSecurity.lean:58-84`): `security_of_ideal`, then `normalize`, then a split on `Q`.
`InstallGame.wins Q` (`Uniform2754FinalGame21.lean:23`) is `r.1 = true ∧ r.2 ≤ Q`, literally the
event `IdealSecure` bounds (`Alias29ColumnContest.lean:82`), so after `normalize` the top's
conclusion is exactly the `IdealSecure` instance for `candidateRun z` and `opponent` at `Q`.

**A family premise.** `Q`, `E` with `Fintype E` (`Uniform2754FinalMessages21.lean:27-28`), `z` and
`opponent` (:49) are section variables the statement mentions, so after the section closes
`fundedMessages21` is universal in them (binder order and implicitness not confirmed by a build).
But `E`, `dist`, `basis`, `dispatch`, `exec` and `receipts` depend on `opponent` and `Q` (through
`RunKey z opponent`, `Dispatch Q` and the receipt amount); only `okRun` and the prices do not. So a
wrapper needs `fam : ∀ opponent Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (…)` over a structure bundling
those six, with `okRun` and the prices given once, in the style of `Ledger.security` (:63-64):
`(kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))` and
`(red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q))`.

**Ranges of `Q`.** Premises in source: `fundedMessages21` (:84) and `fundedResampled21`
(`Uniform2754FinalFixed21.lean:96`): `(low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)`. `externalSearchBound`
(`Alias29ColumnGame.lean:56`): `(low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)`, called at
`q = Q-2`. `security_below_keygen_of` (`Alias29ColumnContest.lean:584`):
`(hkg : ∀ h sk, K ≤ calls h (programs .keygen sk))` and `(hQ : Q < K)`, giving probability 0.
`IdealSecure` (:80) and `Submission.Security` (`ShrincsGolf/Statements.lean:55`): every adversary
and every `Q` with `1 ≤ Q`. `charge_fit`: `(hi : q ≤ 2^127)`. `horizon_fixed`
(`Uniform2754FinalFixedLoss.lean:18`): `(h : 3 ≤ Q)`. So `3 ≤ Q ≤ 2^127` closes from `fam` as in
`Ledger.security` (`hi` by `omega`, then `normalize`); `Q > 2^127` closes by `probEvent_le_one`
(:77), the bound being at least 1; `Q ∈ {1, 2}` needs `security_below_keygen_of (candidateRun z) 3`,
that is `∀ h sk, 3 ≤ calls h (z.key sk)`, a new premise on the free field `z.key`. A floor on the
machine does not transfer: `hcalls` bounds the ideal's calls by the machine's, the wrong direction.
`security_of_ideal_ge` (`Uniform2754FinalCandidateSecureMachine.lean:87`) is on `main`;
`candidateSecurityMachineTen` uses it with `mfloor` and `security_below_keygen_of`, so the ideal keygen floor is not needed. A second route, by reading: the keygen simulation is lockstep (equal
call counts; subsection below), so a wrapper that sets `z.key` to the keygen plan
`Pk.kgPlan (publicTree sk)` could carry the machine floor `KeyFloor.three`
(`Alias29ColumnKeygen.lean:10`: `3 ≤ calls h (machinePrograms candidate .keygen sk)`) to `z.key`
through call equality, without that variant. Caveats: the equality of the two counters is not yet
a lemma, and `KeyFloor.three` is about the old 2,755-byte candidate (subsection below).

**`hout` and `hcalls`** (`security_of_ideal`, Contest:565-568), with `ideal := candidateRun z`:

    (hout : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      (evalWithAnswerFn h (sub.run p input)).output = evalWithAnswerFn h (ideal p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      calls h (ideal p input) ≤ calls h (sub.run p input))

`hout` is equality of outputs for every hash function, not only random ones, per program: keygen
equal to `z.key`; sign equal to `sign` byte for byte, `pack (stamp t b)` and every `none` case
(prepare fails, attempts or budget run out) included; verify equal to `unpack`, one query,
then `z.check`, which may itself query. `hcalls` for sign charges the `secretAt` query, the full
`prep` on every call (`prep_cost`, `Uniform2754ImagesKeptCache.lean:46`: as many calls as `root`)
and every per-attempt query, those of `z.localRun` included; the image must make at least that many for every `h`. **Sizes:** `ideal` has type
`Programs sub.sizes`, so `sub.sizes` must reduce to `Kept.size = ⟨2754⟩` (section 7).

With `fam`, `okRun`, the price facts, the key floor, `hout`, `hcalls` and the sizes, nothing else is
needed by `security_of_ideal`, by reading. In the global line (section 10), `fam` bundles the single
inequality `global` instead of per-key receipts. On `main` this wrapper exists as `candidateSecurityMachineTen`,
with `fam` given as `HasCoupling`. The direct-route corollary replaces `HasCoupling` by input 1 (checklist 2.4.3).

### Ideal programs `main` already has, per program (old in-Lean candidate)

By reading, 24 December. The old in-Lean candidate has 2,755-byte signatures (inferred from use
sites, `Alias29FieldData.lean:35` and `Alias29RetryProgram.lean:12`; its defining module is
excluded), while `candidateRun z` is typed at `Kept.size` = 2,754. So `hout` and `hcalls` cannot
be stated between that candidate's machine programs and `candidateRun z`; the comparison below is
structural.

| program | ideal program on `main` | status | distance to the `Service` field |
|---|---|---|---|
| keygen | `Pk.kgPlan (publicTree sk)` (`Alias29PkExecution.lean:12`) | proved equal to the machine run, output and compressions: `keygenPhysical` (`Alias29SrVerified.lean:25`), given the excluded image facts | none in content: `z.key` can be set to it |
| sign | `Startup.Plan.program` (`Alias29SignExec.lean`) for `Tree.plan sk step`, `step` free | conditional on `Links` (`Alias29SignExec.lean:27`) in `run` (`Alias29SignPhysical.lean:29`); the top-tree part is proved (`sharedPhysical`, `Alias29SrVerified.lean:18`), the per-attempt part is open; `Tree.links` (`Alias29TreeCommon.lean:69`) and `run` have no caller found | a different program from `Kept.sign` (query order, loop combinator, signature encoding); shared: the tree computation (`Retain.erase`, `Alias29RetainFull.lean:18`) and the stream addresses (`Bank.streamIndex`, `Uniform2754ImagesLookup.lean:21`) |
| verify | none | preamble fragments only (for example `Caller.verify`, `Alias29CallVerify.lean:27`); no whole-run statement and no ideal program | all of it: nothing on `main` says what `z.check` must equal |

Both the machine plan and `Kept.sign` rebuild the top tree on every sign call, so call domination
is not lost there.

The two counters: `hashCalls` (`Alias29Sim.lean:56`) and `calls` (`Alias29ColumnContest.lean:404`)
have the same body (one unit per query node under a fixed hash function, repeats counted every
time); no lemma on `main` states their equality, and it has not been checked in Lean that it closes
by `rfl`. The machine-to-plan simulations are lockstep, so they give equal call counts, not just an
inequality: `ExecSim.hashCalls_eq` and `ExecSim.compBlocks_eq` (`Alias29Sim.lean:176`, `:166`),
with `Pk.kgExecute` (`Alias29PkExecution.lean:63`) for keygen and `Startup.execute`
(`Alias29SignRun.lean:19`, under `Links`) for sign. Nothing on `main` assembles these into `hcalls`.
`hout` and `hcalls` quantify over every hash function, all three programs and every input the type
admits, so for verify the ideal must reproduce the machine's result on malformed signatures too.

## 9. Two games

The top bounds the competition game over concrete programs: `experiment` / `InstallGame`
(`Uniform2754FinalGame21.lean`: `after` :16, `wins` :23, `withKey` :24, `domain` :26, `eager` :28).
It has its own lazy-to-eager table step, `InstallGame.eager`.

The older abstract model, the message-search model of the 2,755-era chain, is `run` / `detGame`
(`ShrincsGolfCandidate/Bgs4/Ext2899/DetachedGameR97.lean`: `Prm` :45, `Adv` :55, `run` :220,
`detGame` :250). Its lazy-to-eager result `main_rep` (`DetFMLazyEager.lean:1228`, same folder)
equates, for every adversary, the law of a function of the early count under `run` with empty
streams with an average over an eager product law (`RepAt`, :525; `Psi`, :513); `detGame_eq_blind`
(`BlindGameR97.lean:128`, same folder) extends it to nonempty streams for statistics of the core.

It does not transfer as is: no theorem on `main` links `InstallGame` to `run` / `detGame` (a
simulation from the install trial would be needed); the eager side keeps only the count, so a
general statistic needs an eager replay of the whole core (the martingale layer is reusable); and
the law `main_rep` lands on is not the `baseline μ` of `Slots.Receipts`.

The 2,755-era top had the same coupling step as a hypothesis, `traces` of `externalSearchBound`
(`Alias29ColumnGame.lean:56`, binder :58); the two constructors of its `Comparison`
(`Alias29ColumnLift.lean:19`), `countedComparison` (`Alias29ColumnHiddenLift.lean:52`) and
`Projection.Local.assess` (`Alias29ColumnLocalAvg.lean:35`), have no caller, and its law
`tapeSample` (`RootEarlyBlind.lean:18`) is an adaptive run's computation tree, not a product law.

## 10. Decision recorded

The project lead's ruling of 24 December: the receipts interface is to be global (averaged over keys), not per
key. The per-key form enters only at `mean_gap_le` (`Uniform2754FinalKept21.lean:82`, namespace `KeptNet`; a
different theorem of the same name, over the unkept `Inputs`, is at `Uniform2754FinalPhysicalNet21.lean:81`); `underAverage`
and `mixed_horizon_fixed` (`Uniform2754FinalFixedLoss.lean:29`) need only an averaged bridge
(checklist 2.4.2). `fundedGlobal21` is on `main` (`Uniform2754FinalGlobal21.lean:57`). `GlobalHolds` and `HasCoupling` are at
`Uniform2754FinalCandidateSecure.lean:53-73`.

In that global line: the per-key
`receipts`, and with it every `Evidence`, `Slots` and `Receipts` object, is replaced by one
inequality `global` over the key law `original (runDomain z opponent)`: the mean win probability of
the refreshed trial is at most the mean of `globalPay …` plus `(Q−2)·perAction`. `dist`, `basis`,
`dispatch` and `exec` stay free and enter only through `globalPay`. Three restatements follow the
existing ladder (Guide, Resampled, Messages). What sections 3 and 5 say `receipts` carries,
`global` carries in that line; the ranges of `Q` are as in section 8.

Later on 24 Dec a direct route was written on paper (docs/reduction/Uniform2754WorkerThreeDependencies.md,
unrefereed). It drops `HasCoupling`, but not Service or `LocalMatches`. Its counterpart of `global` is Trace (12):
L ≤ 𝔼X + b₀ and 𝔼X ≤ 𝔼(ℓ+H₊+I) + b₁, with b₀+b₁ ≤ n·`perAction`. Neither route is closed.

## 11. Closed on main: facts without hypotheses

Theorems on `main` with no hypotheses (or only `0 < unit`) whose content feeds an open price input. This
was read, not built (24 December, `src/` at `94e5b0db`); file:line re-checked by grep. Only direct imports
were checked against `tables/EXCLUDED.csv` (this missed `Uniform2754OutsideTripleEdgeTable`, three imports below
`Edge.checked`; for the five rows added 24 Dec before `rates` the caveat is from a transitive import scan, no build); "closed" for a row that imports an excluded module means closed
given that module. Paths are under `src/`.

| Name | File:line | Establishes | Feeds | Caveat |
|---|---|---|---|---|
| `PackedRow.validated` | `Uniform2754ChainRimAges.lean:644` | `Direct guide candidate` | `four` / retained (`Direct`; used by `exactPrice`) | imports `Uniform2754ChainRimGuide` (`tables/EXCLUDED.csv:364`, generator unknown) |
| `Radius.tenDue` | `Uniform2754ChainRadiusProofTenInvoice.lean:220` | `Due guide` for the ten-menu deck (`chargedDeck`) | retained (`Due`), terminal | deck is `Radius.deck` (checklist 2.1.2) |
| `Radius.prunedDue` | `Uniform2754ChainRadiusProofJointLedger.lean:48` | `Due guide` for the pruned deck | retained (`Due`) | as above |
| `Radius.retain` | `Uniform2754ChainRadiusProofTenBudget.lean:41` | `Σ retainedAt ≤ directPrice … + Σ rowCharge + 0.123` | retained, the route without `Current` | hypothesis `0 < unit` only; right side symbolic; goes through `PackedRow.validated` |
| `Radius.charges` | `Uniform2754ChainRadiusProofTenBudget.lean:20` | `dutyPrice chargedDeck = Σ rowCharge` (identity) | terminal | |
| `tripleBudget` | `Uniform2754ChainThreeInvoice.lean:119` | `Σ tripleCap + 2 ≤` 1,870.230649 | three | caps only, not the cost |
| `pruneBudget` | `Uniform2754ChainThreeInvoice.lean:138` | `Σ Σ debit ≤` 1.564343 | three (prune debits) | |
| `interiorCost` | `Uniform2754CompleteInvoice.lean:20` (twin `Uniform2754ChainThreeInvoice.lean:13`) | `totalCost X` is the sum over the 25 interior loads 4 to 28 | complete, three | |
| `completeBudget` | `Uniform2754CompleteInvoice.lean:38` | `Σ completeCap ≤` 376.549258 | complete | caps only, not the cost |
| `Bulk.loadThree` | `Uniform2754ChainWarmProofQ3.lean:34` | `Tight.Witness (2^500)`, load 3, at 147,525e-9 | warm | |
| `Bulk.loadFour` | `Uniform2754ChainWarmProofFourPrice.lean:225` | load 4 at 37,353,309e-9 | warm | imports `Uniform2754ChainWarmProofFourCore` (`tables/EXCLUDED.csv:412`) |
| `Bulk.Capped.loadSix` (and `invoice`, :50) | `Uniform2754ChainWarmProofSixPrice.lean:53` | load 6 at 670,876,215e-9 | warm | |
| `Bulk.Capped.loadSeven` (and `invoice`, :51) | `Uniform2754ChainWarmProofSevenPackedPrice.lean:54` | load 7 at 3,953,141,624e-9 | warm | |
| `Bulk.Capped.validated` | `Uniform2754ChainWarmProofTraceReady.lean:37` | `Correct grid` | warm (`ok` of `withFinal`) | |
| `groupedTotal` | `Uniform2754ChainWarmProofQ3.lean:41` | `Σ groupedCaps = 931.674851055` | warm | arithmetic only |
| the twelve early late totals | e.g. `Uniform2754ChainPrefixProofTrace3U16Total.lean:12` (≤ 78), `Uniform2754ChainPrefixProofRollFour.lean:76` (≤ 745,299), `Uniform2754ChainPrefixProofLeanOnly6U16QuickTotal.lean:80` (≤ 8,189,112) | pooled charge per load 3 to 6 and width ≤ its `EARLY` figure | late O4 | each takes only `bits : ℕ`; transitively imports excluded tables (`tables/EXCLUDED.csv` 319-338) |
| `casesChecked` | `Uniform2754IncompleteD1EmptyCases.lean:22` | the 9 listed cells (loads 4 to 8) are empty | gap | |
| `HighSource.count` | `Uniform2754HighSourceJointLedger.lean:69` | table total = 1,426,764,342 ticks | deep / high | |
| `HighSource.price` | `Uniform2754HighSourceJointLedger.lean:70` | ticks/2^20 + `correction` ≤ 1,361 | deep / high (the arithmetic half of `repriced`) | |
| `Policy.sevenPrice` (`sixPrice`, :20, the same kind) | `Uniform2754ReplaySeven.lean:37` | replay table price ≤ 13,145.55862 (`false`) and ≤ 31,078.74138 (`true`) | top (`replayFits`) | |
| `Edge.checked` (numeric part `numeric`, :63, by `decide +kernel`) | `Uniform2754OutsideTripleEdgePrice.lean:65` | edge row 0 ≤ 9.199 μG | other (edge) | given the excluded `Uniform2754OutsideTripleEdgeTable` (EdgePrice:1 imports EdgeBound, EdgeBound:1 imports EdgePay, EdgePay:1 imports the table; `tables/EXCLUDED.csv:458`, generator unknown), so not from a fresh clone |
| `edgeSplit`, `edgeBound` | `Uniform2754OutsideTripleEdgePrice.lean:81`, :107 | `outsideEdge` = edge row 0 + `late` ≤ 9.199 μG + `late` | other (edge), late | as `Edge.checked`; no theorem on `main` combines the split into a bound on `other` |
| `residualSplit` | `Uniform2754OutsideTripleResidualSplit.lean:93` | `totalResidual` = minor + long + gap + edge (identity) | other | import scan finds no module outside `src/` in its closure apart from the external `VCVio` package |
| `minorZero`, `longZero` | `Uniform2754OutsideTripleResidualSplit.lean:50`, :57 | minor cost 0 at loads n < 4; long cost 0 at n < 10 for `inRange j` | other | range guards only; same module as `residualSplit` |
| `error26` | `Uniform2754OrdinaryHistoryOmitCharge.lean:33` | `tableCost (errorRate 26 1664) ≤` 0.123 μG | four (the 0.123 fee, used by `four26`) | import scan as for `residualSplit` |
| `rates` | `Uniform2754TransportBottomDriverOuterPhysicalExpense.lean:31` | `leafRate ≤ rootRate`, `0 ≤ rootRate`, `2^127·rootRate ≤ 2.501` | top (expense) | |

Range guards only (unconditional in effect): `charge_fit`
(`Uniform2754TransportBottomDriverOuterPhysicalExpense.lean:36`, `charge q ≤ q·8.251·atom` for `q ≤ 2^127`; top
expense), `terminal_all` (`Uniform2754LateProductLastAll.lean:26`, the terminal check over 7 ≤ n ≤ 28, u ∈ {16, 32,
64}, c < 2; late O5) and `allRows` (`Uniform2754LateProductRows.lean:141`, the row checks over the same 132 cells;
late O5). With these, `Box.colZ0` (`Uniform2754LateProductRateColumnTop.lean:12`, no hypotheses) and `Box.allChecked`
(`Uniform2754LateProductRateColumns.lean:39`, `e ≤ 28` only) discharge both hypotheses of `certified`
(`Uniform2754LateProductRateSound.lean:57`), as `cache_fixed` (`Uniform2754LateProductRateIdentity.lean:11`) does;
so the `FixedMatrices` certificate behind `words_of_matrices` is closed on `main` too and O5 lacks only glue.

## 12. Not determined by reading

- Whether `exec` is satisfiable for any `z` with a `keep` that means a real win (if never, the
  theorem is vacuous for every `z`); likewise the unkept `Execution` and `Dispatch.Inputs`.
- Whether `compare` with `clean` really rules out every coupled clean win on untagged, clear rows
  (section 6: the steps are named there, but their composition is a reading, not a Lean proof).
- The internals of `underAverage` and `mean_gap_le`, so which inequality in that chain does the work
  against a large kept award.
- Whether a theorem between the `Family` / `Assembled` layers and `FinalReceipts21` derives `Events`
  from a source other than `recordOf`; not every path up was traced.
- That `transport` elaborates with `Expense.charge` (section 3) is confirmed by namespaces and
  import lines only, not by a build.
- What `alarm` (behind `Dispatch.tag`) flags exactly.
- Whether a submission's `sizes` reduces to `Kept.size` (the installed submission is not in public
  `src/`), and whether `hout` and `hcalls` can hold for any concrete `z` against the real image:
  sign in `candidateRun` re-runs `prep`, the whole top-tree build, on every call.
- Whether `sample`'s adaptive law can be rewritten as a `baseline μ` for some `I` and `μ`.
- Whether a private conditional supplier of `LocalMatches` or of the receipts discharges the
  coupling for any concrete service (checklist 2.4.2 says not for the installed program).
- Build and axiom status of everything cited.

## 13. Verification status of this page

Read-only audits by an external reader, 23–24 December; nothing here was built for the audit. Every
citation on this page was checked against `src/` on `main` at `667472ba4` on 24 December by grep
(`src/` is unchanged from `94633bc63`, the commit the latest audit read). The section 6 citations
and its no-producer claims were re-checked at `667472ba4` by grep over theorem conclusions. Where an audit message
and the source disagreed, the page follows the source. Amended 24 Dec: that check no longer holds for the
citations into the seven files the pin change and the consistency patch edited (next paragraph); those in
sections 1 to 12 (sections 3, 5 and 6) were re-read at `d4107b58d` (`src/` identical to `af113672f`) and corrected.

Section 14 is from reading only: it consolidates read-only reads of `src/` on `main`, 24 December;
nothing in it was built or elaborated. Its citations were checked by opening each file at `src/` on
`main` at `a349a0c12`; line numbers that had drifted in the reads were corrected there. `src/` was
unchanged up to `054b5ade2`. It has changed since: the pin change (`3c5b91943`) edited
`Uniform2754FinalReceipts21.lean` and `…OuterPhysicalKeptMeasured.lean`, and the consistency patch
(`ed8ba760c`) edited `…OuterMeterActual.lean` and `…OuterService{Active,Answered,Finish,Replay}.lean`.
The citations into those seven files were re-checked on 24 December at `af113672f` and corrected in 14.2 to 14.5.

Section 15 is from reading only, like section 14. Its citations on `main` were checked by opening each file
at `src/` on `main` at `38775b8f9`; drifted line numbers in the reads were corrected; the branch citations were
checked on `bramcohen/amine` as fetched the same day.

## 14. What a concrete instance of the top theorem needs

Besides the price inputs (section 4) and the free data `dist`, `basis` and `dispatch`, the top theorem
`fundedMessages21` (`Uniform2754FinalMessages21.lean:71`) takes three inputs:

- `exec` (:75), an execution for every run key and point;
- `receipts` (:85), an `Evidence` per usable key in the support of the original law (off-support keys
  need nothing), whose fields include the three *pins* `hs`, `ho`, `hk`
  and the field `paid`;
- `okRun` (:88), the local-matches input.

None has a producer on `main`: every occurrence is a binder, or a projection passed on. For each, this
section gives its exact type (file:line), what it asserts in words, what on `main` consumes it, what is
missing, and the smallest known change or construction.

**Everything here comes from reading `src/` on `main`; nothing was built.** "Smallest change" means the
smallest found by reading; none had been compiled when it was written. Since then (24 December) the two
small changes of 14.2 and 14.3 have landed on `main` with isolated builds (14.5, steps 1 and 2).

Terms used only here:
- *support*: the points of a finite law that have positive weight;
- *pins*: the `Evidence` fields `hs`, `ho`, `hk`, which fix the execution's secret key, oracle and keep
  to the evidence's own `seed`, `data` and `keep` (not the `pin` of [GLOSSARY.md](GLOSSARY.md), which is a
  forced node in the high-source count);
- *Effect*: `Effect A := OracleComp HashSpec A` (`Uniform2754ImagesKeptProgram.lean:15`), a procedure
  that may query the hash, as opposed to a pure model value;
- *filler*: a trivial execution used at points where no real one is needed.

### 14.1 `okRun` (`LocalMatches`)

**Type.** `okRun : ∀ k, LocalMatches z k` (`Uniform2754FinalMessages21.lean:88`; the same binder in
`fundedResampled21`, `Uniform2754FinalFixed21.lean:100`). `LocalMatches z sk` is defined at
`Uniform2754ImagesKeptLazy.lean:106-112`, for `z : Service` (`Uniform2754ImagesKeptCache.lean:34-37`,
fields `key`, `localRun`, `check`). This `Service` is unrelated to the structure of the same name at
`Uniform2754TransportBottomDriverService.lean:18`.

**Meaning.** For every context `c`, every cached top `v` that the cache evaluation returns, and every
answer `a` that picks a place `p`: the local attempt `z.localRun sk v a p` makes no more hash calls on
`table c` than the model attempt `Bank.searchAttempt` (`Uniform2754ImagesSearchAttempt.lean:14-17`, a
pure value, not an Effect), and its retry flag (`retryOf`, `Uniform2754ImagesKeptCache.lean:67-69`)
equals the model's exactly. Only `localRun` is constrained.

**Consumers (wired).** `LocalMatches z sk` is `∀ c, (Links z sk c).localBound` (`Links`,
`Uniform2754ImagesKeptCache.lean:71-79`). The other field, `top`, is proved without hypotheses by
`root_fee` (`Uniform2754ImagesKeptLazy.lean:93`). `local_tail` (:113) builds the `Links`, and `link`
(`Uniform2754ImagesKeptCache.lean:81`) turns it into `Ready (service z)`, which `paid_moment` and
`paid_tail` consume (`Uniform2754ImagesKeptAggregate.lean:31`, :40). Nothing downstream is missing.

**Missing.** No theorem produces `LocalMatches`, conditionally or not, and `main` defines no concrete
`Kept.Service`.

**A query-free `localRun` cannot work unless the retry flag is constant in the context.** If `localRun`
makes no hash queries, its result, and so its retry flag, is the same for every `c`. The model's flag
reads `c`: mainly through `Bank.rawSearch c` (`Uniform2754ImagesDirect.lean:16`), which supplies the
owner-search cells to `currentVisit` (`Uniform2754ImagesSearchCount.lean:21`) and so the fail bit that
`firstStep` turns into a retry (`Uniform2754CallsSigner.lean:32`); also through `env`, `model` and `trees`
(`Uniform2754ImagesKeptBound.lean:25-27`). Nothing suggests the flag is constant, but no pair of contexts
with different flags was exhibited.

**Nothing on `main` to reuse.** Every per-attempt step is a parameter. `Kept.Body.attempt`
(`Uniform2754ImagesKeptMachine.lean:29`) is filled from `localRun` itself, with obligation `Sim.attempt`
(:53-63). The older `Loop.Body` (`Alias29RetryProgram.lean:17`) is abstract in every user and typed at a
different signature and status type. The one concrete step is a dummy that always stops
(`Alias29SrChoice.lean:15`).

**Smallest construction.** Two pieces:
1. a concrete `localRun` that queries the hash, reading the owner-search cells and the upper gates the way
   `searchAttempt` does;
2. one simulation lemma comparing that Effect with the model on every table: calls dominated, retry flag
   equal. The model half exists: `Bank.searchAttemptBound` (`Uniform2754ImagesSearchAttempt.lean:19-31`)
   ties `searchAttempt` to the task's attempt. No lemma on `main` compares any Effect with the model.

**`z.key` and `z.check`.** They enter only through `candidateRun z = programs (engine (service z))`
(`Uniform2754FinalRun21.lean:50`; `programs`, `Uniform2754ImagesKeptProgram.lean:52-55`). No hypothesis
mentions them; they are constrained only through `receipts`, whose amount is a win probability computed
with the real `key` and `check`. Separately (section 7), nothing relates `candidateRun z` to a submission's
machine programs.

### 14.2 `exec` (`Kept.Execution`)

**Type.** `exec : ∀ k e r H, Fresh.Kept.Execution (basis k) (fixedFailures z opponent k) (dispatch k) e r H`
(`Uniform2754FinalMessages21.lean:75`). The structure is at
`Uniform2754TransportBottomDriverOuterPhysicalKeptExecution.lean:51-65`:
- `sk : SecretKey`, `oracle : Table → Hash`, `keep : Table → Prop`: a secret key, an oracle per table, and
  the set of kept tables;
- `valid` (:55): every kept winning table comes from a `Valid` network (`Network.Valid`,
  `Uniform2754TransportBottomDriverOuterMeterActual.lean:39-44`: `consistent` on seen places and
  selected-region queries, `pk`, at least 3 keygen calls, at least one call per sign);
- `compare` (:56-65): on every coupled, untagged, clear row, a kept win has its outside reads OK and is
  not `Certified`.

**Inhabitants.** `keep := fun _ => False` is the simplest inhabitant, because `valid` and `compare` both
take `wins ∧ keep` as a premise. It is not the only one: any `keep` intersected with the conclusions of
`valid` and `compare` works. So `Execution` alone forces nothing; what matters is how much real win mass
the `keep` keeps, since `paid` must pay for what it drops (14.4).

**Where `valid` and `compare` are used.** `supply` (:66) copies the execution into `Retained`
(`Uniform2754TransportBottomDriverOuterPhysicalRetained.lean:34`). `keptRecord` (same file, :50) uses
`valid` only at a table where `wins ∧ keep` holds, and `compare` only where the table `W` wins and is kept
and the fee is below 1. Through `Kept.book` (`Uniform2754TransportBottomDriverOuterPhysicalKept.lean:47-54`)
an execution is needed at every `(e, r, H)`; see 14.3.

**Obstruction 1: global consistency (removed on `main` 24 December).** Before the patch below,
`Valid.consistent` (`Uniform2754TransportBottomDriverOuterMeterActual.lean:40`) was `Consistent (oracle U) U`
(`Uniform2754TransportBottomDriverResolver.lean:23-24`): every query whose address is a cell `k` must
return `U k`, for all queries, not only those the run reads. Single-block queries have an address in the
cell range (`addr`, `Uniform2754TransportBottomDriverService.lean:30`), and frame queries `msg r m`
(`Alias29ColumnMessage.lean:22`) are single-block (`mkQuery`, `Alias29Query.lean:65-66`). On frames the
merged oracle ignores the base hash and the free `data` (`rawReply`, `Alias29ColumnReply.lean:21-23`).
So under the pin `ho`, consistency forces the frame cells of `U` to equal the combined rows (`combined`,
`Uniform2754TransportBottomDriverOuterFrames.lean:37-38`), while `rawAverage`
(`Uniform2754TransportBottomDriverOuterPhysicalRaw.lean:43`) draws the table and the rows independently.
A `keep` that implied `Valid` therefore kept a negligible share of the win mass. The consumer that needed
consistency in this global form was `finish` → `replay_all`
(`Uniform2754TransportBottomDriverOuterServiceFinish.lean:44`,
`Uniform2754TransportBottomDriverOuterServiceReplay.lean:68`).

**The patch (on `main` 24 December at `ed8ba760c`).** The interface patch from the public branch
`bramcohen/valid-local`, with a two-proof repair (checklist 2.2.2), replaces that field by consistency on
seen places and on queries in `selectedRegion` (`Uniform2754TransportBottomDriverVacant.lean:15-16`) only:
`Valid.consistent` (`…OuterMeterActual.lean:40-41`), and `MenuConsistent`
(`Uniform2754TransportBottomDriverOuterServiceActive.lean:35-37`; docstring :34, consumed by `on_menu`, :43,
and at :117), which `Passed` (`…OuterServiceFinish.lean:36-41`, as its first conjunct, :39) and `replay_all`
(`…OuterServiceReplay.lean:68`, hypothesis `ok : MenuConsistent c ss H V`) now take in place of
`Consistent`; `finish` (`…OuterServiceFinish.lean:44`) passes it on. `answered`
(`…OuterServiceAnswered.lean:35-38`) takes consistency at the one query `q` it reads (:37:
`∀ k, addr q = k.val → H q = BitVec.ofFin (V k)`). The two forms meet through `seen`: `x.seen budget U` is
`actualMask (x.start (Q-2)) x.specs U` (`…OuterMeterStamp.lean:36`), `seen_same` (:37-38) rewrites the observed
mask to it, and `uncapped` (`…OuterMeterActual.lean:45`) uses that rewrite (:51-52) to get `MenuConsistent`
from `Valid.consistent`. `OutsideOK` (`…OuterServiceReplay.lean:56`) covers the reads outside the selected
regions. The global `Consistent` no longer appears in `Valid`, `Passed`, `finish` or `replay_all`. Line numbers
in the patched files shifted: `uncapped` :44 to :45 and `Dispatch.positive` :58 to :64 (`…OuterMeterActual.lean`),
`Certified` :62 to :67, `certify` :66 to :71 and `clean` :91 to :96 (`…OuterServiceFinish.lean`); `OutsideOK`
and `replay_all` did not move. Frames lie outside every selected region: an
address there is a ring or root packet (`Layout.addresses`, `Uniform2754TransportBottomDriverTarget.lean:64-65`),
whose low byte is 231 (`Ring.packet`, `Uniform2754CallsAddress.lean:24-25`) or 0 (`Root.packet`, :74-77),
while a frame address has low byte 3 (word 0 of `words` is 3, `Alias29ColumnMessage.lean:14`, and
`packWords`, `Alias29Query.lean:9-10`, puts word 0 in the low 64 bits); these byte values were re-read on
24 Dec. So, by reading, the patch removes obstruction 1, and with it the conflict with the independent draw of
table and rows in `rawAverage`. The first build of the patch failed on 24 December at one proof
step; the repaired patch built in isolation the same day (closure of the top theorem: 5,417 modules,
0 failures, 0 private-only imports). Not determined by reading: whether a `keep` with real win mass meets `valid`
and `compare` under the local form; the open part moves to `OutsideOK` and `compare`.

Obstruction 2 was the pin `hk` (14.3); it is also removed on `main` (24 December).

### 14.3 The pins `hs`, `ho`, `hk`

**Type.** Fields of `Fresh.Kept.Evidence` (`Uniform2754FinalReceipts21.lean:47`), at :53-58, each with the
binders `∀ e, ∀ b ∈ support (SF (encoded p e)), ∀ r, ∀ H ∈ support (ST (encoded p e))`:
- `hs : (a (e,b) r H).sk = seed e r`
- `ho : (a (e,b) r H).oracle = fun U => mergeH (data e r U) b H`
- `hk : (a (e,b) r H).keep = fun U => keep e r U (combined b H)`

with `seed`, `data`, `keep` the evidence's own fields (:50-52). In words: the execution's key, oracle and
keep are the evidence's, and the keep may depend only on the outer index, the starts, the table and the
combined rows `combined b H`. Since 24 December (`main` `3c5b91943`) all three are demanded only for `b`
in the support of `SF` and `H` in the support of `ST`; before that they were total in `b` and `H`.

**Obstruction 2 (removed on `main` 24 December).** The `compare` conclusions read `H` itself (through
`observed` and `cells`), not only `combined b H`. On the support `H` can be recovered from the combined rows
by decoding; off the support it cannot. A keep that contains those conclusions therefore fits `hk` only on
the support. Off the support the pins now impose nothing, so any filler will do.

The totality is in the data, not in the `mono` step. `Family.pays`
(`Uniform2754TransportBottomDriverOuterMeterFamilyCost.lean:35-41`) calls `RootGame.mono`
(`RootGameMean.lean:10`) with hypothesis `lower_cost`
(`Uniform2754TransportBottomDriverOuterMeterSavings.lean:61`), which holds for every `Trial`; restricting
`mono` to the support buys nothing. What is total is `a : ∀ e r H, Execution`, through `Kept.book`. A
filler `keep := fun _ => False` off the support makes `valid` and `compare` vacuous there, but the glued
keep is not a function of the combined rows, so with the total pins a trivial off-support filler broke
`hk`.

**Consumer.** The pins have exactly one consumer, `Fresh.Kept.measured`
(`Uniform2754TransportBottomDriverOuterPhysicalKeptMeasured.lean:67-81`), called at
`Uniform2754FinalReceipts21.lean:105-106`, `Uniform2754FinalFlexible21.lean:74-75`,
`Uniform2754FinalInstalled21.lean:107-108` and `Uniform2754FinalRun21.lean:93-94`. `main` constructs no
`Evidence`. `measured` applies the pins one point at a time through `actual` (:56-61) inside the `cover`
argument of `ready` (`Uniform2754TransportBottomDriverOuterPhysicalKeptExecution.lean:97-113`), and that
argument already carries `fib ∈ support` and `H ∈ support`; before the change `measured` discarded both,
and it now passes both to the restricted pins (:80-81). Downstream the
inequality is integrated with `expectedValue_mono_of_support` in those two variables (`charge_raw`,
`Uniform2754TransportBottomDriverOuterPhysicalRaw.lean:61-64`).

**Change (done).** Restrict the pins to `b` and `H` in the support. That is two declarations: the
`Evidence` fields and the signature of `measured`. Done on `main` 24 December at `3c5b91943` (checklist
2.2.2): all three pins restricted to the support in `Evidence` and in `measured`; no downstream lemma
changed, and the four call sites pass the pins through unchanged. Isolated build of the top theorem's
closure: 5,417 modules, 0 failures, 0 private-only imports.
`SecretKey` and `Hash` have closed terms (`ShrincsGolf/Parameters.lean:68`, `ShrincsGolf/Oracle.lean:35`).
By reading, the law's weight is zero exactly off the support; the identification of the scene's law with
`decodeLaw` that this uses is `supply_eq` (`Uniform2754TransportBottomDriverOuterWired.lean:49-54`).

### 14.4 `paid` (`Slots.Receipts`)

**Type.** `paid : slots.Receipts μ amount (rawAverage ξ (originalScenes p) (award v seed data keep))`
(`Uniform2754FinalReceipts21.lean:64`). `Slots.Receipts amount kept`
(`Uniform2754TransportBottomDriverOuterPhysicalReceipts.lean:33-41`) is data (a `Type`), not a `Prop`. Its
fields, under the baseline law (`together`, `Uniform2754TransportBottomDriverOuterPhysicalPair.lean:45`: an
index drawn from `μ` and an independent uniform answer vector):
- `prefixData`: each slot's data depends only on the index and the answers before it (`Prefix`,
  `Uniform2754TransportBottomDriverOuterPhysicalTape.lean:41`);
- `actual`, `clean`: two rational payoffs on runs;
- `game`: `amount` is at most the mean of `actual`;
- `remains`: the mean of `clean` is at most `kept`;
- `one`, `classified`: up to 7 marks per slot, each `Single` or `Double`
  (`Uniform2754TransportBottomDriverOuterPhysicalTargets.lean:65`,
  `Uniform2754TransportBottomDriverOuterPhysicalPair.lean:31`), a "guess the fresh answer" event priced at
  most 2^-256;
- `covers`: for every run, `actual ≤ clean + Σ_j (marks of slot j + fee j)`, where `fee j` is 1 on a late
  repeat (`Late`, `Uniform2754TransportBottomDriverOuterPhysicalStage.lean:33`).

**Consumer.** Only `transport` (:42-51), whose conclusion `amount ≤ kept + ofReal (charge q)` (`charge`,
`Uniform2754TransportBottomDriverOuterPhysicalExpense.lean:35`) is all any consumer needs: `ready` sets
`rawLaw := s.transport μ proof` (`Uniform2754TransportBottomDriverOuterPhysicalKeptExecution.lean:105`;
the parallel `ready` at `Uniform2754TransportBottomDriverOuterPhysicalReadyLaw.lean:55`, :63). `paid` does
not involve the pins: `award` (`Uniform2754TransportBottomDriverOuterPhysicalKeptMeasured.lean:53-54`) is
built from `seed`, `data` and `keep` only.

**Missing.** No producer, conditional or not, on `main`, and no concrete `Slots` term.

**Shortest path.** With trivial slots (no finals, so every fee is 0) and zero marks, every field except
`game` and `remains` is free by reading, and a term exists if and only if some rational `c` has
`amount ≤ c ≤ kept`. So for a real keep the content is exactly the coupling "observed win ≤ kept award
average":
- `amount` is the win probability of the trial for the key. It is definitionally the observed win:
  `fundedMessages21` calls `fundedResampled21` (`Uniform2754FinalFixed21.lean:83`), which calls
  `fundedGuide21` (:103) with `trial := refreshedTrial z opponent sites` and `win := fun _ =>
  InstallGame.wins Q` (:104), which calls `fundedRun21` (`Uniform2754FinalGuide21.lean:75`); there
  `Fresh.Kept.measured` is applied at amount `observedWin trial win k`
  (`Uniform2754FinalRun21.lean:88-94`), and `observedWin k` is `Pr[win k | trial k]`
  (`Uniform2754FinalProgram21.lean:33`). `fundedReceipts21` is not on this path (its only caller is
  `Uniform2754FinalWeighted21.lean:59`);
- `kept` is the mean, over the outer index, the starts, a uniform table and uniform rows, of `award`: a
  win with the pinned key and oracle that the keep keeps. It is `rawAverage`
  (`Uniform2754TransportBottomDriverOuterPhysicalRaw.lean:43-45`), an average of `ofReal` of a rational
  mean of a rational-valued function, so by reading `ofReal` of a rational; no lemma on `main` states it.
  Taking `c` to be that rational, the condition above is just `amount ≤ kept`, plus a small rationality
  lemma for `rawAverage`;
- the coupling is a law-preserving map from fresh runs to (index, starts, table, rows) under which a clean
  fresh win is a kept physical win.

`Ans` and `Target` are inhabited (`Ans := BitVec 256`, `Alias29Scan.lean:11`; `Target` has the
constructor `none`, `Uniform2754TransportBottomDriverOuterPhysicalOutputs.lean:46-49`), but `candidates
none` is empty (:53) and where a target is demanded, as by `Witness.target`
(`Uniform2754TransportBottomDriverOuterPhysicalTargets.lean:85`), it must cover every success, so the
choice is not free.

Real slots and marks are needed only if the coupling holds just up to collision-type events. Their mass is
then paid from `charge (Q−2) ≤ (Q−2)·8.251·2^-256` (`charge_fit`,
`Uniform2754TransportBottomDriverOuterPhysicalExpense.lean:36`), and nothing on `main` helps build those
slots. Under the 24 December decision for a global, key-averaged comparison (section 10), the per-key
coupling would be replaced by its average over keys. The coupling's shape is unchanged; the per-key
`Receipts` term is replaced, since the global line needs no per-key `remains`
([CHECKLIST.md](CHECKLIST.md), item 2.4.2).

### 14.5 Smallest path to an instance

1. [done] Restrict the pins to the support in `b` and `H` (14.3): on `main` at `3c5b91943`.
2. [done] Repair the `bramcohen/valid-local` patch until it builds, and land it (14.2): on `main` at
   `ed8ba760c`. Still open: whether other non-frame queries land in a selected region.
3. [new Lean, substantial] An execution built from the evidence's own `seed`, `data` and `keep`, with
   `valid` and `compare` proved on the support (14.2, 14.3). Open: whether the network's `pk` and `low` conditions hold for the intended networks.
4. [mathematics: a coupling to construct] A keep large enough to carry the coupling "observed win ≤ kept
   award average" and small enough for `valid` and `compare`, then `paid` from trivial slots (14.4), or
   its key average in the global line (section 10). Open: a lemma that `rawAverage` is `ofReal` of a
   rational; whether collision-type events force real slots.
5. [new Lean, substantial] A concrete querying `localRun` and its simulation lemma against
   `Bank.searchAttempt` (14.1). Open: the definitions it must mirror (`table`, `cached`, `Bank.fixedBuild`,
   `Bank.fields`, `firstStep`), so its size.

Steps 1 and 2 are done; step 5 is independent of the rest. Steps 3 and 4 are one design question, the
choice of `keep` (for the receipts and global lines; the direct route has no `keep`, and its counterparts are
the dispatch, Trace premise, local charge and Trace (12) items of checklist 2.4.3): step 3 rested on 1 and 2, which are done; step 4 shares the keep with step 3 (`paid` does not mention the
execution). Outside these three
inputs, the link from a submission's machine programs to `candidateRun z` is still needed (section 7).

### 14.6 Not determined

From the reads; items a later read settled are left out.
- Whether two contexts with the same cached top give different model retry flags (which would make every
  query-free `localRun` fail provably).
- Whether the owner-search cells are disjoint from the cells `cached sk` reads.
- The definitions of `table`, `cached`, `Bank.fixedBuild`, `Bank.fields` and `firstStep` in detail, hence
  how large the simulation lemma of 14.1 is; and the byte length of `Format.Sig`.
- The bodies of `liveTrial` and `livePackets`, so whether the public key that `key` returns is used outside
  the game.
- Whether a non-frame query (keygen, hot or other tags) lands in a selected region.
- Whether the frame queries in obstruction 1 are all the `msg` of `Alias29ColumnMessage.lean`
  (`Uniform2754ImagesMessage.lean` also mentions `msg`; not compared).
- Whether `runtime`, `rows` and `status` are unchanged under `substitute`, which the claim that `Valid` and
  the `compare` conclusions do not read `b` relies on.
- Whether off-frame consistency on `data` conflicts with the frame part (none seen).
- Where `mergeH` and `overlay` are defined (only their behaviour lemmas were found in `src/`).
- The converse of `mem_support_tab` (`Alias29ColumnRandom.lean:109`), the exact shape of a table's support.
- Whether trivial slots with zero marks demand a `Target` at all (`classified` uses `Single` and
  `Double`, whose bodies were not reread for this).
- Whether anything outside the `Uniform2754Final*21` files destructures an `Evidence` (none found by grep).
- Build and axiom status of everything in this section, except the two landed changes of 14.5 (steps 1
  and 2), whose isolated builds passed.

## 15. The six price items: how each reaches the top theorem

By reading only (24 December, public `main`; nothing built, nothing elaborated). This section asks, for each
price item of checklist 2.1, which input of `fundedMessages21` it feeds, whether `main` has a lemma from the
item's chain end to that input (a *bridge*), and what is still open. `high`, `four`, `three` and `other` are
the top's inputs (`Uniform2754FinalMessages21.lean:77`, :79, :80, :81). Kinds: *Lean* (glue or a term to
write), *numeric* (a literal or finite check), *mathematics* (an inequality still to be proved). Rows for
three, complete and incomplete repeat the reads summarised in checklist 2.1.3 to 2.1.5.

| Item | Top input (file:line) | Bridge on `main` | Open hypotheses | Kind |
|---|---|---|---|---|
| late (2.1.1) | `other` (FinalMessages21:81) | yes, for the late part: `residualSplit` (`Uniform2754OutsideTripleResidualSplit.lean:93`) and `edgeSplit` / `edgeBound` (`Uniform2754OutsideTripleEdgePrice.lean:81`, :107), the latter given the excluded `Uniform2754OutsideTripleEdgeTable` (section 11) | 5 (O1 to O5) | O1 numeric with Lean, O2 numeric, O3 mathematics, O4 Lean, O5 Lean |
| retained (2.1.2) | `four` (FinalMessages21:79) | no, and the direction is wrong (finding a below) | 4 | warm figure and terminal sum numeric; `Current` and the posted-side bridge Lean |
| three (2.1.3) | `three` (FinalMessages21:80) | yes; `tripleRows_actual` is on `main` (`Uniform2754LightTriplePrice.lean:25`; compiled on `bramcohen/amine` 23 and 24 Dec) | 3: the `Menus` choice, `cap`, the 25-row bound (plus a computable mirror) | Lean, mathematics, numeric; all levels rest on the literal allowance tables `tripleWord` / `tripleTicks` / `reserveTicks` (`Uniform2754ChainThreeInvoice.lean:71-101`), committed with no generator on `main` (numeric, unreproduced table; Three below) |
| complete (2.1.4) | `other` (FinalMessages21:81) | yes; `completeRows_actual` and `residual_bridge` are on `main` (`Uniform2754LightCompletePrice.lean:12`, `Uniform2754LightResidualBridge.lean:13`) | 1 family: 25 `Paid` terms | cells mathematics, totals numeric |
| incomplete (2.1.5) | `other` (FinalMessages21:81) | yes; `gapRows_actual` and `residual_bridge` are on `main` (`Uniform2754LightIncompletePrice.lean:26`, `Uniform2754LightResidualBridge.lean:13`) | 2 families: `book : hasPrices` and 2,016 `CellCheck` terms | `hasPrices` Lean (over an uncommitted module); `CellCheck` numeric (likely needs a mirror) |
| deep (2.1.6) | `high` (FinalMessages21:77) | not needed: the same proposition | 4 on `repriced` | Lean, numeric, mathematics, numeric; `repriced` stops at 1,361, above 1,012.982 whatever the hypotheses, so mathematics on the accounts route (off `main`) dominates |

**Late.** Chain end `weightedLate` (`Uniform2754ChainLateProofDpWeightedClose.lean:12`): `Edge.late * 10^6 ≤
batchedTargets.late`, through `pooledFitAt` (`Uniform2754ChainLateProofDpPooled.lean:61`) and `pooled_split`
(:18, an equality with no hypotheses); the sum check is `decide +kernel`. To the top: `residualSplit` gives
`totalResidual` = minor + long + gap + edge, and `edgeSplit` / `edgeBound` give edge = edge row 0 + `Edge.late` ≤
9.199 μG + `Edge.late`, with no hypotheses but given the excluded `Uniform2754OutsideTripleEdgeTable` (EdgePrice:1 imports EdgeBound, EdgeBound:1 imports EdgePay, EdgePay:1 imports the table; `tables/EXCLUDED.csv:458`, generator unknown), so not from a fresh clone; no theorem on `main` combines the split into a bound on
`other`, and nothing imports `weightedLate`'s module. Not elaborated: that `Edge.late` inside `…Lag.Physical.Late.Rows`
resolves to `Triple.Edge.late` (`def late`, EdgePrice:78) is inferred from the namespace nesting; the only
`…Edge` namespace in `src/` is `Triple.Edge`, and `Prices.low` (`Uniform2754ChainPhysicalInvoiceBudget.lean:35`,
its `latePrice` at :37) uses the same name. `other` as a whole still waits for complete and incomplete. Open:
O1 `weightedProjection` (pooled projected ≤ 89609654), from the uncommitted generated module imported at
WeightedClose:1; O2 `directTotals` / `directAmounts`, from an uncommitted generated module; O3 `hi` of
`weightedDirect` (`Uniform2754ChainLateProofDpDirectBound.lean:42`), the direct recurrence for loads 7 to 28,
with no producer on `main` (24 Dec, outside Lean: an independent exact replay reproduces all 66 numerators of the
direct bound; checklist 2.1.1); O4 `lo` of `weightedDirect` (DirectBound:40), loads 3 to 6, totals committed and glue
unwritten; O5 `series` of `weightedIncomplete_of_series` (`Uniform2754LateIncompleteSeries.lean:18`), loads 7 to
28, glue on `main` as `weightedIncompleteClosed` (`Uniform2754ChainLateProofDpIncompleteClosed.lean:22`; no build recorded here). Load ranges and units
match (dates j ≥ 32 and loads ≥ 3 on both sides; ticks are 2^-20 μG, equated exactly by `pooled_split`).

**Retained.** Chain ends: `Radius.allocation` (`Uniform2754ChainRadiusProofTenBudget.lean:32`), `dutyPrice
chargedDeck ≤ 117.578906`; `withFinal` (`Uniform2754ChainWarmProofTraceLimited.lean:185`), `∑ retainedAt ≤
charge … + dutyPrice E + 0.123`; or `Radius.retain` (TenBudget:41), only `0 < unit`, `∑ retainedAt ≤
directPrice … + ∑ rowCharge + 0.123` (not live: no certificate at `directWord`, checklist 2.1.2). None has callers and none gives a number for warm. On `naturalDeck gridUnit` (the route of docs/reduction/Uniform2754WorkerThreeWarm.md): `naturalChecked` for `Due`, `joinedBound` for `dutyPrice E ≤ ∑ joined`, and loads 3 to 5 closed by `paidJoinedThree`, `paidJoinedFourOnce` and `paidJoinedFive`. Open: `now : Current`
(`Uniform2754ChainRimWarmIdle.lean:24`) on the `withFinal` route, with no producer and, by reading, false for the
unpatched sources (the rate repair, docs/reduction/Uniform2754WorkerThreeWarm.md, branch `bramcohen/w7-warm-current-fix`, makes it reflexive, pending the integrated build, running 24 Dec); the warm figure (no evaluation on `main`; the only proof, on a branch, closes at 958.920, 7.296
above the 951.624 booked); the terminal sum over loads 3 to 28 of `rowCharge i` ≤ 117.578906 (`cost` holds by
reflexivity at `q := rowCharge`), or, on `naturalDeck gridUnit`, ∑ `joined` over loads 6 to 28 ≤ 116.196386432 μG (on paper at 103,713,886,858 billionths of a μG,
docs/reduction/Uniform2754WorkerThreeLastWalk.md, unrefereed, on the `fdc99f47` definitions); and the posted-side bridge (finding a). Load ranges (loads 3 to 28) and units
(μG, the same 0.123) match.

**Three.** Chain end `byGrid` (`Uniform2754ChainThreeGrid.lean:184`), `totalCost tripleRows ≤` 1,870.230649.
The top takes `Triple.actualThree` (`Uniform2754OutsideTripleResidual.lean:14`), which keeps load 3
(:10-12); no file on `main` names both `actualThree` and `tripleRows`. Open: a `Menus` term, the per-row `cap`,
and the 25-row overrun bound, which as written likely needs a computable mirror (checklist 2.1.3). Every level
rests on the literal tables `tripleWord` (`Uniform2754ChainThreeInvoice.lean:71-96`), `tripleTicks` (:98-99) and
`reserveTicks` (:100-101), which `tripleBudget` (:119) sums against the target; no generator on `main` produces
them and they are not in `tables/EXCLUDED.csv`. 24 Dec, by a cell-for-cell comparison outside the public tree: the
booked table equals saved per-cell tables rounded up (1,500 cells at 2^-20 μG, 375 kept cells at 2^-32, 150 zero,
25 reserves); the total 1,870.230649 is the exact sum 1,870.230648312717 rounded up; the 1,500 cell prices come
from a floating-point computation that has not been reproduced and is not in the public tree. The C++ replay
`jointcover_*.cpp` cited elsewhere as the source of 1,870.23 is an unrelated computation (corrected 24 Dec). A
paper attempt at a computable cap (maximum over head bits) found it likely too loose at width 64 (inflation up to
14.3% against a 2.6–5.1% row reserve); open.

**Complete.** Chain end `CompleteInvoice.complete` (`Uniform2754CompleteInvoice.lean:77`), `totalCost otherRows
≤` 376.549258, from `∀ i, ∃ ticks, Paid i ticks`. In `Paid`, `cell` is mathematics (an event probability over
buckets of up to 28 tickets) and `total` a literal check; row 0 is vacuous (checklist 2.1.4).

**Incomplete.** Chain end `Stem.D1.checkedInvoice` (`Uniform2754IncompleteD1CellCheck.lean:52`), `totalCost
gapRows ≤ 50813/100`. Open: `book : hasPrices`, stated over a generated module that is not committed, and 2,016
`CellCheck` terms whose `fits` is natural-number arithmetic and whose moment side likely needs a mirror
(checklist 2.1.5).

**Deep.** Chain end `repriced` (`Uniform2754HighSourceJointLedger.lean:74`), ≤ 1,361, the lowest literal figure on
`main`; `trimQuote` (`Uniform2754ChainRepairGapTrimQuote.lean:19`) gives 1,798.63972 and `poolBy`
(`Uniform2754HighEndpointFine.lean:95`) is parametric, not evaluated. The 1,361 is fixed by the tables (`count`,
:69, 1,426,764,342 ticks; `price`, :70; `correction` = 28287/10^6 + 6528/2^24 = 0.028676,
`Uniform2754HighSourceTable.lean:151`, so the table side is 1,360.697), so weaker hypotheses cannot lower it. No bridge is needed: `high` and
`deep` of `fit` (`Uniform2754ChainPhysicalInvoiceFit.lean:20`) are the same proposition, as is `deep` of
`batchedFit` (`Uniform2754ChainPhysicalInvoiceBatched.lean:35`, :36). Open on `repriced`: `early` (an
`EarlyQuote` per k < 3, i < 98; its constructor `payEarly`, `Uniform2754HighSourcePay.lean:50`, has no callers),
`joint`, `late` (a `LateBound` per endpoint) and `corr`. The booked figure needs the accounts route
(`deep_of_accounts`, `src/Uniform2754OrderedDeepAccounts.lean:60` on `bramcohen/w5-owner-followups`, eleven
named premises), whose open items are in checklist 2.1.6. The reduction notes docs/reduction/Uniform2754WorkerThreeDeep.md and docs/reduction/Uniform2754WorkerThreeGuard.md give a route to the booked 1,012.982 by a scalar test; the late complete cells H are priced in Guard (inequalities (1) and (2), read 24 Dec); the early price B is open (checklist C3); the generated inputs are checklist C6a to C6c.

**Finding a: retained is a direction mismatch.** The top input `four` bounds the *posted* table:
`tableCost (posted (netComputed choose) 26) ≤ fourPrice/10^6` (FinalMessages21:79). `four26`
(`Uniform2754OrdinaryHistoryProbePickFundedLedger.lean:57`) turns that into `tableCost actualFour ≤
(four + 0.123)/10^6`, and `retained_exact` (`Uniform2754FinalLoads21.lean:13`) equates `actualFour` with
`∑ retainedAt / 10^6`. Every retained chain above that reaches the retained line (`withFinal`, `retain`;
`allocation` bounds only the terminal duty price) bounds `∑ retainedAt`, the *actual* side, which the top derives
rather than takes; `main` has nothing from actual to posted, and `four26` is a one-way `≤`, so the converse does
not follow from it (inferred). Feeding retained to the top needs a posted-form supplier (`posted_le_of_bands`,
`src/Uniform2754ChainBandsPosted.lean:13`, on `main`) or the fit form of the top, also on `main`
(`candidateSecurityBatched`, section 4), which takes `Inputs.retained` directly. Actual-side forms of
the top (`Uniform2754FinalBoard21Actual`, `…FinalRun21Actual`, `…FinalGuide21Actual`, `…FinalFixed21Actual`,
`…FinalMessages21Actual`) are on `main` (compiled on `bramcohen/amine` 24 Dec).

**Finding b: the pool in the top statement rejects the batched figures.** The top's `pool` is
`d1 + (fourPrice+threePrice+residualPrice+123/1000) ≤ 576518678/10^5`, that is 5,765.18678
(FinalMessages21:83). At the batched figures (`Uniform2754ChainPhysicalInvoiceBatched.lean:9-21` and
`Uniform2754ChainPhysicalInvoiceBudget.lean:32-33`, :44-45), lo = 1,870.230649 + 376.549258 + 508.13 + 1,144
+ 951.624 + 117.578906 + 0.123 + 9.199 = 4,977.434813 and d1 = 1,012.982, so the sum is 5,990.416813, over the
pool by 225.230033 μG (exact fractions of the literals, checked for this section). `cap2` (lo ≤ 4,980, :82)
passes with 2.565187 to spare at the booked warm 951.624 (at 958.920 lo is 4,984.730813 and `cap2` fails
by 4.730813; the cap belongs to the replay route; under `allPagesFit`, the store route, there is no cap on lo and 5,997.712813 is inside
6,237.8397285 by 240.1269155; the ten-load replay route on `main` (section 4) admits the batched figures with 75.5525) and `cap1` (d1 ≤ 2,731) passes. So `fundedMessages21` as stated on `main` can be
instantiated only at the older targets, whatever happens to the six items; the batched figures need the
pooled-both form of the top (pool 6,237.8397285, `pooledBoth`, `Uniform2754ChainDetailedLedger.lean:52`), and
that form of the top is on `main` as `fundedMessages21Pooled` (section 4, "The totals" and "The rebased variant is small");
`allPagesFit`, which supplies that pool, is itself on `main`.

**Superseded since the read.** The read found no bridge from `otherRows` and `gapRows` to `other` and a missing
load-3 zero for the gap. A bridge module is now on `main`: `Uniform2754LightResidualBridge`
(`residual_bridge`, `totalResidual * 10^6 = totalCost otherRows + totalCost gapRows + outsideEdge * 10^6`, and
`residual_le`), marked UNTESTED; compiled on `bramcohen/amine` 24 Dec. It rests on `gapRows_actual` (`Uniform2754LightIncompletePrice.lean:26`), which already covers the load-3 cells, so no separate load-3 zero lemma is needed on that route.

**Not determined by reading.**
- Whether any of this elaborates as read (nothing was built).
- How loads 3 to 6 of the late incomplete piece are covered (`series` covers loads 7 to 28 only).
- Whether the deck of `tenDue` matches the `E` that `withFinal` needs (`Radius.deck` against `ChainRim.deck`).
- The contents of the uncommitted generated modules: the late shared rows, the late direct fees, and the D1
  catalog behind `hasPrices`.
