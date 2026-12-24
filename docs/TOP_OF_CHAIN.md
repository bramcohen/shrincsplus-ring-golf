<!-- Supporting note for checklist item 2.4.2. Consolidates five read-only audits of public main, 23–24 December 2026. Status: a reading of source, not a build; nothing here is proved in Lean unless it cites a theorem that is. Progress is tracked in CHECKLIST.md. -->

# The top of the chain as it stands on `main`

**What this note is.** One page on what the highest public security statement, `fundedMessages21`,
says, what is proved under it without any assumption about the candidate's verification, and what
its hypotheses leave open. It serves checklist item 2.4.2 ([CHECKLIST.md](CHECKLIST.md), section
2.4) and does not repeat that item's per-hypothesis detail; it links to it. It concerns the old
point (2,754-era literals, the 2,753 fallback line). The 2,752 candidate has no counterpart
statement on `main`. Terms: [docs/GLOSSARY.md](GLOSSARY.md).

**Date and scope.** Read off `main` at `2789cd87e`, 24 December 2026. Every Lean name below carries
a `file:line` checked by grep against `src/` at that commit. Paths are relative to `src/`.

## 1. The statement

`fundedMessages21` (`Uniform2754FinalMessages21.lean:71`), in the namespace
`…Strong2754.JointServices.KeptNet`, with section variables `Q`, `E` (:27-28), `z : Service` and
`opponent : Adversary Kept.size` (:49). Its conclusion (:89-90):

    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤ ENNReal.ofReal (Q · (1/2^127))

`experiment` is the vendored competition game over programs (`Alias29ColumnContest.lean:76`; the
game itself at :67). The bound is for one fixed `opponent` and one `Q`; the field
`Submission.Security` (`ShrincsGolf/Statements.lean:55`) quantifies over all adversaries and all `Q ≥ 1`.

Its hypotheses, by binder name and group:

- **Numeric price inputs and caps** (:76-83): `high`, `choose : Reentry.Ordinary2754.Guide`, `four`,
  `three`, `other`, `cap1 : d1 ≤ 2731`, `cap2 : … ≤ 4980`, `pool`. Closed facts about constants;
  none mentions `z`. Status: checklist 2.4.2, "price inputs at the top".
- **Query range** (:84): `low : 3 ≤ Q`, `hi : Q-2 ≤ 2^127`.
- **`okRun : ∀ k, LocalMatches z k`** (:88). `LocalMatches` is at
  `Uniform2754ImagesKeptLazy.lean:106`.
- **`exec`** (:75): for every run key and every `e r H`, a `Fresh.Kept.Execution` (structure at
  `Uniform2754TransportBottomDriverOuterPhysicalKeptExecution.lean:51`), over the caller's own data
  `dist : RunKey z opponent → Law E` (:72), `basis : … → Physical.Basis` (:73; structure at
  `Uniform2754TransportBottomDriverOuterTier.lean:29`) and `dispatch : … → Dispatch Q` (:74;
  structure at `Uniform2754TransportBottomDriverOuterMeterDispatch.lean:33`).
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
- `experimentBound` (`Uniform2754FinalEager21.lean:97`): from `okRun` alone, the win probability is
  at most 2^-132 plus `biasFactor` times the mean over keys of an ideal packet quantity. Uses
  `excludedMean` (:60) for the cycle-cutoff loss.
- `refreshedMean` (`Uniform2754FinalFixed21.lean:60`): an equality turning that mean over keys into
  the mean over `original (runDomain z opponent)` of the win probability of `refreshedTrial`.
- `renew_mean` (`Uniform2754FinalResample21.lean:18`): resampling the placed table entries (`renew`,
  :15) leaves the mean win over the table draw unchanged. It equates means only, not per-key
  probabilities.
- Cost theorems on `Kept.programs`: `low` (`Uniform2754ImagesKeptEvaluate.lean:18`, sign makes at
  least one call), `sign_bound` (`Uniform2754ImagesKeptBound.lean:35`), `paid_moment` and
  `paid_tail` (`Uniform2754ImagesKeptAggregate.lean:31`, :40), `tail_of_links`
  (`Uniform2754ImagesKeptCache.lean:102`), `local_tail` (`Uniform2754ImagesKeptLazy.lean:113`), and
  the unconditional `root_fee` (`Uniform2754ImagesKeptLazy.lean:93`), `lazy_cost` (:45), `leafCalls`
  (`Uniform2754ImagesKeptLeaf.lean:48`), `leaves_paid` and `root_exact`
  (`Uniform2754ImagesKeptConstruction.lean:48`, :61), `prep_cost`
  (`Uniform2754ImagesKeptCache.lean:46`). Every one bounds a hash-call count; none speaks of the
  value keygen, sign or verify returns.

So everything after `refreshedMean` is a bound on one mean of observed win probabilities, and
`receipts` is what supplies it.

## 3. What each hypothesis carries

| hypothesis | what it constrains | producer on `main` | where its content would have to come from |
|---|---|---|---|
| `high`, `four`, `three`, `other`, `choose`, `cap1`, `cap2`, `pool` | numeric constants of the price sheet | none for `high`, `four`, `other`; near suppliers only (checklist 2.4.2) | finite computations: evaluations of the table costs and the glue lemmas listed in 2.4.2 |
| `low`, `hi` | the query range | none needed: the caller's `Q` | the outer certificate handles other ranges |
| `okRun` | `z.localRun` only: call counts at most the model search's, and the retry flag equal to the model's | none; consumed only | a concrete `z` and a proof for it (checklist 2.2.6, 2.4.2) |
| `exec` | per key, a choice of `sk`, `oracle`, `keep` with `valid` and `compare` (`…PhysicalKeptExecution.lean:55-65`) | none; trivially inhabited with `keep := fun _ => False`, since `keep` sits in the premise of both | must be built from the evidence's own `seed`, `data`, `keep` (`Uniform2754FinalReceipts21.lean:53-55`) |
| `receipts` | per usable key: observed win of `refreshedTrial` at most the kept physical award plus a charge | none; `Slots.Receipts` (`Uniform2754TransportBottomDriverOuterPhysicalReceipts.lean:33`) is constructed nowhere | the coupling between the candidate's game and the dispatch world (section 4 below): the reduction |
| `dist`, `basis`, `dispatch` | the physical side's data | free parameters | chosen together with `exec` and `receipts` |

The receipts' content, field by field: `Evidence.paid` (`Uniform2754FinalReceipts21.lean:61`) is a
`Receipts μ amount kept` with `kept` the raw average of `award`
(`Uniform2754TransportBottomDriverOuterPhysicalKeptMeasured.lean:53`). `Receipts` has `game : amount ≤ E_baseline[actual]` (:37), `remains : E_baseline[clean] ≤ kept` (:38), `classified` (:40) and the
pointwise `covers` (:41). `baseline` (`Uniform2754TransportBottomDriverOuterPhysicalPair.lean:45`)
is `together μ (counting (Fin q → Ans))`: an index drawn from `μ` and an independent uniform answer
vector. `transport` (`…PhysicalReceipts.lean:42`) concludes `amount ≤ kept + ofReal (charge q)`. The
index type `I` and law `μ` are existential fields of `Evidence`
(`Uniform2754FinalReceipts21.lean:56-59`), so `game` alone is trivially satisfiable; the constraint
is that one baseline law carries `game`, `covers`, `remains` and `classified` together.

## 4. The single link

The candidate is the tuple (`z.key`, `z.check`, `opponent`, the secret key `k.1` of the run key).
The dispatch world is the tuple (its network's programs `x.c.pg`, public key `x.c.pk`, adversary
`x.c.adv`, and the seed `seed e r`). `Network.c` is a `Common sz` with free fields `pg`, `adv`,
`tp`, `pk`, `choice`, `fallback` (`Uniform2754TransportBottomDriverOuterServiceSpec.lean:33-39`),
and `Network.sz` is free too (`Uniform2754TransportBottomDriverOuterMeterNetwork.lean:34-36`).
`Dispatch.select` returns an arbitrary network for each table and mask (`…MeterDispatch.lean:34`).
`Network.Valid.pk` (`Uniform2754TransportBottomDriverOuterMeterActual.lean:41`) says only that the
dispatch's own keygen returns the dispatch's own `pk`; `success` (:36) runs the dispatch's own
programs against its own adversary. `Execution.sk` is pinned to the free `seed` by `hs`
(`Uniform2754FinalReceipts21.lean:53`), not to `k.1`.

So, by reading, the two worlds are related at exactly one place: the inequality `amount ≤ kept + charge` that `receipts` asserts. Apart from that, `z` reaches the hypotheses only through query
footprints (`runDomain`, then `fixedFailures`) and through `z.localRun` in `okRun`.

**The degenerate check.** Take `check := fun _ _ _ _ => pure true` and a `key` that returns a fixed
public key without calls. An opponent that makes no signing queries and outputs any fresh message
with a buffer that `unpack` accepts (one exists: `recover`, `Uniform2754ImagesKeptBytes.lean:35`)
wins with probability close to 1, apart from the cutoff event. The conclusion says at most Q/2^127.
The theorem is still consistent: `okRun` does not see `check`; `exec` sees `z` only through the
failure class, which a check with the same query pattern leaves unchanged; so the hypothesis that
cannot be met is `receipts` (jointly with `exec`, since they share `dist`, `basis`, `dispatch`),
whose amount is now about 1. For this `z` the theorem is vacuous, which is correct. The point for
the real candidate is the other direction: nothing in the theorem's structure makes `receipts` hard
to state or forces it to carry verification; all of the verification content sits inside an
unconstructed hypothesis. Whoever constructs `receipts` supplies the coupling: a proof that the real
install-game win under `k` is dominated by the dispatch awards. That is the reduction.

Not checked: that `WithinLifetime` holds for an empty signing log, which the example uses.

## 5. The program object and the submission

`candidateRun z = programs (engine (service z))` (`Uniform2754FinalRun21.lean:50`), for an abstract
`z : Service` (`Uniform2754ImagesKeptCache.lean:34`) with fields `key`, `localRun`, `check`.
`service` (:39) fixes `prepare := prep` (:32), the cached top-tree build, and copies `key` and
`check` unchanged; `engine` (`Uniform2754ImagesKeptMachine.lean:49`) and `programs`
(`Uniform2754ImagesKeptProgram.lean:52`) make verify one hash query followed by `z.check` (`verify`,
:48). `candidateRun z` has the type `Programs Kept.size` (`Programs` at
`Alias29ColumnContest.lean:46`; `Kept.size = ⟨2754⟩`, `Uniform2754ImagesKeptBytes.lean:10`), the
same type as `machinePrograms sub` (`Alias29ColumnContest.lean:49`). Nothing on `main` states an
equation or a domination between them.

Free in the top theorem: `key` and `check` (no hypothesis constrains them) and, beyond
`LocalMatches`, `localRun`. There is no concrete `Service` term on `main`.

Three things are missing to reach a submission:

1. a concrete `z`: a `key`, a `localRun` mirroring the per-attempt work of the sign image, and a
   `check` mirroring verify;
2. `LocalMatches` for that `z`;
3. a link from `machinePrograms` of the submission to `candidateRun z`: output equality per program
   and call domination for sign. This is the shape of the premises `hout` and `hcalls` of
   `security_of_ideal` (`Alias29ColumnContest.lean:563`), which turns `IdealSecure ideal` (:80, all
   adversaries and all `Q ≥ 1`) into `sub.Security`.

Status of item 3 for the old point and the candidates: checklist 2.4.2 (`okRun`) and section 3.

## 6. Two games

The top bounds the competition game over concrete programs: `experiment` / `InstallGame`
(`Uniform2754FinalGame21.lean`: `after` :16, `wins` :23, `withKey` :24, `domain` :26, `eager` :28).
It has its own lazy-to-eager table step, `InstallGame.eager`.

The older abstract model is `run` / `detGame`
(`ShrincsGolfCandidate/Bgs4/Ext2899/DetachedGameR97.lean`: `Prm` :45, `Adv` :55, `run` :220,
`detGame` :250), the message-search model of the 2,755-era chain. Its lazy-to-eager result is
`main_rep` (`ShrincsGolfCandidate/Bgs4/Ext2899/DetFMLazyEager.lean:1228`): for every adversary, the
law of a function of the early count under `run` with empty streams equals an average over an eager
product law (`RepAt`, :525; `Psi`, :513). `detGame_eq_blind`
(`ShrincsGolfCandidate/Bgs4/Ext2899/BlindGameR97.lean:128`) extends it to nonempty streams for
statistics of the core.

Why it does not transfer as is:

- no theorem on `main` links `InstallGame` to `run` / `detGame`; using `main_rep` would need a
  simulation from the install trial to that model;
- the eager side keeps only the count, so lifting it to an arbitrary function of the final state
  needs an eager replay of the whole core with its step lemmas re-proved (the martingale layer is
  statistic-agnostic and reusable);
- the law `main_rep` lands on is not the `baseline μ` of `Slots.Receipts`.

The 2,755-era top had the same coupling step as a hypothesis, `traces` of
`Ledger.externalSearchBound` (`Alias29ColumnGame.lean:56`, binder :58); the two constructors of its
`Comparison` (`Alias29ColumnLift.lean:19`), `countedComparison` (`Alias29ColumnHiddenLift.lean:52`)
and `Projection.Local.assess` (`Alias29ColumnLocalAvg.lean:35`), have no caller, and its law,
`tapeSample` (`RootEarlyBlind.lean:18`), is the computation tree of an adaptive run, not a product
law. Detail: checklist 2.4.2, `receipts`.

## 7. Decision recorded

24 December, lead's ruling: the receipts interface is to be taken global (averaged over keys) rather
than per key. The per-key form enters only at `mean_gap_le` (`Uniform2754FinalKept21.lean:82`);
`underAverage` and `mixed_horizon_fixed` (`Uniform2754FinalFixedLoss.lean:29`) need only an averaged
bridge (checklist 2.4.2). A theorem `fundedGlobal21` is written on the public branch
`bramcohen/amine`; it is not yet on `main` and not yet built.

## 8. Not determined by reading

- Whether `exec` is satisfiable for any `z` with a `keep` that means a real win. If it never is, the
  theorem is vacuous for every `z`.
- The internals of `underAverage`, `mean_gap_le`, `Certified` and `OutsideOK`, so which inequality
  in that chain does the work against a large kept award.
- The value of `charge (Q-2)` in `transport`. A definition `charge` exists at
  `Uniform2754TransportBottomDriverOuterPhysicalExpense.lean:35`; that it is the one `transport`
  uses was not traced.
- What `alarm` (behind `Dispatch.tag`) flags exactly.
- Whether `WithinLifetime` holds for an empty log (used in section 4).
- Whether `sample`'s adaptive law can be rewritten as a `baseline μ` for some `I` and `μ`.
- Whether a private conditional supplier of `LocalMatches` or of the receipts discharges the
  coupling for any concrete service (checklist 2.4.2 says not for the installed program).
- Build and axiom status of everything cited.

## 9. Verification status of this page

Read-only audits by an external reader, 23–24 December; nothing here was built for the audit. Every
citation on this page was checked against `src/` on `main` at `2789cd87e` on 24 December by grep.
Where an audit message and the source disagreed, the page follows the source.
