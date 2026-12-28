# Using completeness to identify the public signing log

Unrefereed paper proof at K = 5713 for
[the three images](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Images2752.lean#L13-L16).
Source links fix `a5260b9df4abb06ec4d0acdbef39b85aed0f19d2`.
Use one table at a time, including on an installed sample after
any change of coordinates. All probabilities of deletion below
are under the original game.

**Result.** With the honest completeness premise already needed
for the certificate, spend `2^−128` once at the top. On every
retained positive row there is a genuine top pair, and every
signing action issues bytes at the first present opening for
any compatible physical mask. The correspondence holds for
every prefix, including repeated messages. Both the candidate
walk length `2^25` and the posted length `2^26` work in this
correspondence. No separate inference from a successful core
lookup to a successful machine exit is needed.

This strengthens the path input of
[Machine §§1–4](Uniform2754WorkerThreeMachine.md#1-statement)
and [Opening grant §2](Uniform2754WorkerThreeOpeningGrant.md#2-exactly-the-helpers-of-a-processed-prefix).
Section 2 gives an alternative last step that keeps an additive
loss. [Machine reader §5.3](Uniform2754WorkerThreeMachineReader.md#53-zero-additive-loss) absorbs the loss using four
initial reads and uses §1 and §§3–6 here. Section 3 gives
the call floor for both images on **all** tables. Sections 4–6
give the mask condition, a construction and
the log argument. Completeness, failure laws and agreement
of public histories enter at different steps.

**Build scope.** These are paper implications with source
references. At this pin the
[build warning](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransferGame.lean#L30-L35)
says that `Uniform2754FinalGame21` reaches excluded tables.
The public smoke check therefore does not check this use of
`eager` or the importing module with `winChance` and
`trialStep_mean`. [The all-message equivalence file](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/EveryMessageUniv.lean#L1-L5)
also carries the author's `UNTESTED` label.

## 1. One deletion before change of measure

Let s be `images2752`, pg its
[`machinePrograms`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnContest.lean#L46-L64),
and take the player, Q, D and seed sites of Machine §1. Include
in D, for each sk, the footprint of the lifted
[`everyMessageSucceeds`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Programs.lean#L105-L113)
and the domain of the game. Include the other coordinates used
in the physical construction, in particular all one-block
requests. The extra unions are finite. On the full extension
H of a table h on D put

    All(sk,H)  iff  for every m, (eval H (s.honest sk m)).success = true.

Here `eval` means `evalWithAnswerFn`. More precisely use the
Boolean deletion test

    X(sk,h) = !(eval H (s.everyMessageSucceeds sk)),   H = extend D ∅ h.

Inside the negation use [the exact all-message program](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Programs.lean#L105-L113)
for the same s as pg. Its output on the fixed H is true
exactly on `All(sk,H)` by
[`every_true_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/EveryMessageUniv.lean#L9-L22).
Hence X is true exactly on ¬All. Assume
[`s.Completeness`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Statements.lean#L21-L24).
By [`everyMessage_probability_eager`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/HonestOracleEager.lean#L40-L51)
and [the value of `FAILURE`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Parameters.lean#L37-L44),

    Pr_{h uniform on D}[¬All(sk,H)] ≤ 2^−128                         (1)

separately at each sk. For this complement step use
[`tsum_probOutput_tableDraw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnContest.lean#L231-L237).
The finite table law has total mass one. Split its mass into
the event and its complement. Since the first has mass at
least `1−FAILURE` and `FAILURE = 2^−128 ≤ 1`, the second has
mass at most `FAILURE`. The complement is taken **after**
the universal quantifier.
Here are the two changes of law justifying that comparison.

1. For the fresh oracle in the premise,
   [`withRandomOracle_eager`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/HonestOracleEager.lean#L13-L31)
   lifts the hash-only program and writes its law as the
   pushforward of `tableDraw D` under fixed evaluation. There
   are no player coins here. The footprint inclusion for this
   lift is precisely why we enlarged D. Thus (1) is about X
   on that table draw, with one table shared by all m.
2. Independently write the *whole* security experiment by
   [`eager`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalGame21.lean#L28-L56)
   on **the same D**. This time the footprint covers the
   counted game, including adaptive queries and verification.
   The table and key coins are independent, and exchanging
   their two finite means gives, at fixed sk, the very same
   `tableDraw D` and `extend D ∅` as in step 1. The inner
   probability integrates the player's coins at that table.

X is now a function of sk and the initial table. Testing it
creates no queries in the game and consumes no counter. The
argument uses no distribution of an oracle conditional on a
player transcript. There is no factor for the number of
messages or for how many times one is signed.

**Honest fields lemma (paper).** Let `s = submission kg sg vf`.
For the same types and parameters as in
[`certificate_of_paths`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Assembly2752.lean#L76-L104),
take just

    k : KeyEvidence s A
    m : MachineEvidence s Salt Body ordinary
    a : AverageEvidence s.

Then `s.Completeness ∧ s.CompressionBudgets`.

**Proof.** Factor out lines 85–101 of that theorem. From
`k.path,k.fits` use `Keygen.total_and_terminates` for the
key result. Use `fixed_candidate_limits` on `m.verify_room`
and the closed paths of `m.verify_path`. This supplies the
cycles input of `Issued.verify_sign`. The room inequality
follows by adding 293410 to `m.verify_room` and comparing
with the instruction limit. The wire, query, acceptance,
issue and verification fields of m thus give `agree`.
For each sk use the budget equivalence of `k.path sk`
with `k.fits,k.covers sk,k.cost sk` for the key moment.
Split on `a.failures`.

* In the direct case use `completeness_of_lost_key_run`
  with the key result, `agree`, `a.key` and the given tail
  and budget. Pair the key moment with `signMoment_le_direct`
  followed by `(a.model sk).direct` in `compressionBudgets_iff`.
* In the split case use `honest_fields_of_average` with
  that key moment and model, the key result, `agree`,
  `a.lost,a.eK,a.key` and the small, cover and early bounds.

This proves both conclusions without a security hypothesis.

**Assembly.** Give this version of the security implication
the additional argument `complete : s.Completeness`.
Take the first component of the preceding lemma from the
same k,m,a *before* applying `certificate_of_paths`. Pass
`complete` to the security implication and the resulting
security proof to the unchanged certificate theorem. No
projection from the certificate being constructed is used.

At fixed sk write w(h) for
[`winChance`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransferGame.lean#L62-L66),
the actual chance with the whole counter, and put

    v(h) = 1[All(sk,H)] w(h).

Since `0 ≤ w ≤ 1` we have `w ≤ 1[¬All] + v`. The
[eager identity](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalGame21.lean#L28-L56)
and (1) leave the ordinary mean of the nonnegative rational v.
Use [`transferAtKey`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransfer.lean#L115-L126)
directly on v. Its ideal term is the mean in which we draw a
uniform coefficient layout, then a uniform raw table in that
fibre, and install it on a uniform table z on D.

For clarity, for raw packet table r use the following continuation.
Draw z. Form H′ by extending `install (σ sk) D (sites sk) r z`.
If `All(sk,H′)` is false return `(false,0)`. Otherwise take
`runFixed H′ (after pg player sk) 0`. For each fixed z the chance
of `wins Q` is v at the installed table. The first branch loses
even at Q=0. The second branch has precisely the original
meter and the original signing log. Averaging over z proves the
`paid` premise of
[`idealEqTrial`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransfer.lean#L134-L153),
as in [the two cases of `trialStep_mean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransferGame.lean#L91-L117).
This is a new choice of continuation. The existing
[`transfer_of_machine`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransferGame.lean#L126-L155)
uses its own tree test.

Consequently, with `actual` the original probability of winning
within Q, β the same bias factor, and b(sk) this installed
probability of a counted win,

    actual ≤ 2^−128 + β E_sk b(sk).                                (2)

The optional refresh and the reordering of the z and r averages
from Machine §2 still work because the continuation includes the
test. No estimate on `¬All` under installation is needed. This is
an unnormalized restriction. All later averages keep the mass
of the losing samples. In particular, never infer fresh uniform
answers by conditioning on `All`.

On a table passing the test, expand
[`honest`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Programs.lean#L85-L103).
There is a returned public key pk, the same for every message.
Each m returns some bₘ, and direct verification on (m,pk,bₘ)
succeeds. The ordinary pure maps in pg preserve these options.
Apply [Signer visit §§1–2](Uniform2754WorkerThreeSignerVisit.md#1-successful-issues)
to any one m, for example the zero message. It supplies the
genuine ordered pair Y and its actual three key calls, even if
the player never asks to sign. By the same proof at every m the
top tree and Y agree across all issues. The auxiliary run on the
zero message creates **no** log entry, release or charge. This
removes the need for a separate top-miss test in (2). In the
honest proof the top miss may still require its own estimate.

## 2. Passing (2) to the P comparison

Here is the arithmetic with the actual term carried through.
As in Machine §1 require `E_sk b(sk) ≤ E_keys amount`. Keep
the law, comparison and loss premises of
[StoreUA](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPTopPoint36StoreUA.lean#L39-L67)
or [StoreUAC](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPTopPoint36StoreUAC.lean#L37-L65),
and the other numerical and window inputs of that same version.
Replace only its `top` estimate by

    actual ≤ F + β E_keys amount,        F = 2^−128.                 (3)

All the following steps work for any nonnegative rational
`F ≤ 2/2^127`. Work at `3 ≤ Q`, `q = Q−2 ≤ 2^127`. Write [x]₊
for the cast of a rational through `ENNReal.ofReal`. Let
`pay k = amount k − gap k` with truncated subtraction. By
`amount k ≤ pay k + gap k` and the loss premise,

    actual ≤ [F]₊ + [β]₊ (E_keys pay + [q · perAction]₊).            (4)

There is no subtraction of infinities in this inequality. To see
the pointwise inequality directly, if gap is infinite it holds,
if only amount is infinite then pay is infinite, and otherwise
it is ordinary truncation at zero.

For precision about the reuse of the pinned result, construct
[`WitnessPinnedUA`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPWitnessUA.lean#L50-L60)
with its numerical argument `actual` set to **β times the mean
of amount** (using the nonnegative cast on β). Its original
top hypothesis with `2^−132` now follows by nonnegativity.
Use [`witnessPinnedUA_of_comparison`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPWitnessUA.lean#L108-L127)
with exactly the ledger, short and weak arguments at the bottom
of the chosen Store theorem. Retain the fields `law`, `short`,
`window`, `weak` and `unit`. None contains this numerical
argument. Discard its `bridge`. In particular we have not
derived (3) with `2^−132` for the actual probability.

To recover the main price on a strong key, for `q < 380688`
use `short`. Otherwise take the pinned window and its inequality
from `window`. Use the same cell arguments as
[`witnessed_point2752_at92CellsSTUA`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPTopPoint36CellsTrueUA.lean#L34-L59).
The chosen receipt gives the mean and fee hypotheses and the
diagonal bound on every cell. Apply `mean_cells`,
`regular_cellsT` and `high_point2752_92`. Use `dptEntry` and
`cutoff_point2752` at the window's row. The diagonal price is
at most c and c is at most `Fo(w.row)·L/10^6` by `Fpt36_eq`.
Apply [the `boundOffAT` step](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPWitnessOffsetAPinnedSTrueUA.lean#L49-L60)
with these inputs and `hF_point2752`, rewriting the two grids
by the pin equalities. This gives
`pay k ≤ [allowanceAt q]₊`. Use `weak` for the factor-three
price and `unit` for the remaining keys.

Finish with [`mixed_horizon_fixed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalFixedLoss.lean#L17-L58)
on the **original** actual probability, the three prices and
(4). The reason this works is visible in
[`pay_limit`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalOuter.lean#L16-L45).
The term including β, the unusable mass and the per-action debit
is bounded by `q/2^127`. Exactly `2/2^127` separates this from
`Q/2^127`. In these units completeness uses one half of one
unit, leaving three halves. No per-action money or retry money
has been spent for (1).

In (4) F is the **entire** fixed loss, outside β. We used X
instead of the old tree deletion, so F here is `16/2^132`.
If retaining a separate deletion of cost `1/2^132` on the
same original law, use their union, test the union in the
continuation as well, and take `F = 17/2^132 ≤ 64/2^132`.
The room for an additional loss beside `1/2^132` is exactly
`63/2^132` in this last step. None of this room is available
as a direct increase of the inner price in `pay_limit`.
This explains the use of `mixed_horizon_fixed` for the last
step. The original Store top premise would be too restrictive.
The X continuation for `transferAtKey` and `idealEqTrial`,
the new implication with its completeness argument, and
the bridge (2)–(4) to this final arithmetic are all paper
steps. At this pin
[`transfer_of_machine`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752MachineTransferGame.lean#L124-L147)
still uses the tree test and the deletion `717/2^142`.

For `Q−2 > 2^127` the desired bound follows from total mass one.
Section 3 covers `Q < 3`. The comparisons and receipts above are
requirements of the conditional reduction. Their existence, and
any price for agreement of an installed table with a transported
one, are separate from this change to the final step.

## 3. The call floor on every table

For all sk,H,m, independently of §1, the numbers of
[`calls`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnContest.lean#L404-L424)
of pg on key generation and on signing (sk,m) are each at
least **380724**. This includes failures and unfinished exits.
In particular the `floor` and `low` fields of
[`Valid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterMeterActual.lean#L36-L45)
hold for these programs. They require at least three calls
at key generation and at least one at each signing input.
[Machine reader §1.1](Uniform2754WorkerThreeMachineReader.md#11-below-the-first-parent) also uses the keygen bound to prove
two probability inequalities for small budgets. No `CandidateImage`
or `KeyEvidence` premise is needed for either call bound.

Use [`keygen`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/HT3Launch2752.lean#L134-L148)
with the sign and verify images of s, and
[`loaded_signer`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/HT3LaunchSigner2752.lean#L98-L106).
Here are their bounds through the first parent.

| Initial state | Instructions at most | Cycles at most | Blocks |
|---|---:|---:|---:|
| Key generation | 29276477 | 87096653 | 380724 |
| Signing | 31226469 | 89047881 | 380724 |

The following argument is needed because
[`Runs`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/LeafMarkPlain.lean#L27-L45)
records compression blocks. Each call consumes at least
one block, so the two Lean prefix totals only give the
**upper** bound 380724 on calls in those prefixes. They
cross-check the arithmetic below. The **lower** bound uses
the following paper strengthening and the itemization into
one-block calls. Strengthen each prefix by recording the
difference of the call counts
between its entry and exit, with arbitrary remaining fuel. On
`Runs m H s t i j b` this difference is the count for the first
i instructions. Indeed set the continuation fuel to zero. The
result must have exit `unfinished`, state t and b compressions,
as in [`segment`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/HT3LaunchSigner2752.lean#L69-L80).
Induct on i in [`execute`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Riscv.lean#L198-L225).
At a positive i there is no fault or halt at this step, since
that would change the exit. For an ordinary step the count is
unchanged and the next state is fixed. For HASH the same H fixes
the successor for every continuation fuel. This step adds one
call and a positive number of blocks by
[the argument check](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Riscv.lean#L163-L182).
Thus the induction splits both counts, and the same prefix
works with extra fuel. In particular b=0 forces zero calls and
b=1 forces **one** call. Both differences add under composition.

For a longer interval use its construction, retaining the
intermediate existential witnesses.

* The [group requests](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/TreeLeafPrf2752.lean#L49-L70)
  are single queries at width 64. Use the
  [collection and sequence](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/TreeLeafPrf2752.lean#L148-L207)
  and [the group run](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/TreeLeafPrf2752.lean#L240-L254).
  Equivalently, take the cut with `pure` continuation in
  [`fixed_prefix`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/TreeLeafFixed2752.lean#L19-L39)
  **before** projecting to the evaluated execution. Then
  [`ExecSim.hashCalls_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29Sim.lean#L176-L184)
  gives the number of calls of `queries`. Induction on its
  length gives one per term. There are 34 groups of 12 and a
  final group of four, giving `34·13+5 = 447` calls.
* Use the one-block case at each
  [plain step](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/LeafMarkPlain.lean#L71-L96)
  and [folded step](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/LeafFoldRun.lean#L39-L79).
  Retain the intermediate state on each iteration of
  [`repeat_plain`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/LeafMarkPlain.lean#L121-L139)
  or [`rounds`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/LeafFoldRun.lean#L115-L133).
  Preparation, the endpoint and loop control are ordinary.
  Thus [`all_chains`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/LeafAllLoop.lean#L108-L125)
  gives `41+21·42 = 923` calls for each leaf. Repeat this
  argument through the [leaf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/LeafAllRun.lean#L58-L81)
  and [group](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/LeafAllGroup.lean#L16-L46)
  constructions and [the group induction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/LeafTreeRun.lean#L18-L49).
  This gives `412·923 = 380276` additional calls. It includes
  every group and the shortened first column.
* All remaining work through the first parent adds just one
  call, by [`carry`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/HT3Launch2752.lean#L119-L132)
  and the ordinary entry steps in the two proofs above.
  The sum is `447+380276+1 = 380724`.

Both instruction bounds fit the fuel
[`CYCLE_LIMIT`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Parameters.lean#L47-L52).
Use the limit minus the prefix length as remaining fuel.
Any following execution only adds calls. Use [`run_calls`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FloorBridge.lean#L35-L46)
and `calls_map` for the two output projections. This proves the
floor. For `Q < 3` use
[`floor_of_calls`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FloorBridge.lean#L74-L87).
In fact the small branch is empty throughout `Q < 380724` by
[`security_below_keygen_of`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnContest.lean#L584-L604).

On a counted win let A be the number of player hash queries, J
the number of sign requests and V the number of verification
queries. By [`compile_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverExact.lean#L36-L49)
and [`Raw.eval`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRaw.lean#L41-L68),

    A + V + 380724 · (1+J) ≤ Q,    J ≤ 2^40,
    length(events) = A + J + V ≤ Q−380724.                        (5)

The key contributes the first floor. Each issue contributes its
actual cost and a single event. Other queries contribute one of
each. In the last computation `hash_eval` counts V, including
repeated inputs. The Boolean gives
[`within`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverCut.lean#L15-L22).
For the restriction on the player use
[`replay_length`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverUnderCap.lean#L37-L59)
and [`under_exact`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverUnderExact.lean#L15-L38),
with `low` weakened to one and `floor` to three. Apply (5) again
to the restricted run. Its event budget q leaves room for the
terminal step. No verifier query is appended to the budget
after this calculation.

## 4. A compatible failure mask

We first give a pointwise construction. A probability law on
masks is a further input. Work at fixed sk and H. For m put
`zₘ = initialState s .sign (sk,m)` and

    r₀(m) = start (H(seed zₘ)),      xᵢ(m) = r₀(m) + i in ZMod (2^92),
    Aᵢ(m) = H(msg xᵢ(m) m),        I = 2^25.

These are the [seed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/SignSeed2752.lean#L36-L45)
and [salt convention](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnMessage.lean#L61-L72)
of Signer visit §3. Use the genuine pair Y from §1, or for this
local argument the pair from any one successful issue.
For place p with last coordinate lf₃ write

    τ(p) = (Y_(1−[lf₃≥256]) / 2^19 / 5) mod 75723

using natural divisions. Use `τ` on the place of the packet for
the argument mark of
[`Digest.pick`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752DigestCensus.lean#L16-L26).
The equality to the actual comparison follows from
[Signer slots §2](Uniform2754WorkerThreeSignerSlots.md#2-saving-the-top-and-computing-the-mark).
All the following statements refer to **completed** results of
the indicated calls in successful sign runs. Include their
earlier paid visits, including the ones that led to a retry.

Use [the four finite sets of `Failures`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/MomentKeyMass.lean#L12-L22).
For a picked place `p = (lf₀,lf₁,lf₂,lf₃)` use the following
addresses. The second through fourth coordinates as a triple
are denoted by `p.2`, and similarly for shorter suffixes.

| Machine call | Miss in the scan history | Address | Set in f |
|---|---|---|---|
| HT2 | third | lf₃ | top |
| HT1 | second | (lf₂,lf₃) | suffix |
| HT0 | first | (lf₁,lf₂,lf₃) | branch |
| Owner | owner | p | leaf |

Call f compatible for the runs in question if, in each row, a
return of zero puts its address in the set and a return of one
keeps it out. There is no condition on a lower tree that was
never reached. In particular at a paid miss it matters which
higher calls already succeeded. The two bits updated by
[the history test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752DigestRates.lean#L14-L35)
are different from the four tests of
[`Census.keep`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29Census.lean#L29-L35).
Write `K(f)` for that keep set. Then

1. A visit with all four successes has `p ∈ K(f)`.
2. A paid miss has `p ∉ K(f)`.
3. A picked place skipped by the history test is outside `K(f)`.
   A hit of the row bitmap points to an earlier zero of HT2 at
   that row. A hit of the pair bitmap points to an earlier zero
   of HT1 at precisely that pair. The two addresses were proved
   in [Signer visit §§3.2 and 5.1](Uniform2754WorkerThreeSignerVisit.md#32-hypothesis-and-one-answer).
   A changed lower leaf, route or cut cannot change the matching
   address. There is no corresponding bitmap inference from a
   `first` or `owner` miss.

These implications continue to hold if the four successful
calls used to certify a *test* place come from four different
issues at the respective addresses. Only the four membership
tests in `K(f)` are needed there.

### 4.1 Existence before sampling the message answers

One can construct compatible sets without examining which
messages the player signs. Freeze sk and the restriction of H
to all packets **except** those with low byte 2 or 3 in their
first word. For each of the four address spaces take as its
set all addresses at which there is a completed zero in some
successful signing execution, over all messages and all
extensions of the restriction. Use all preceding visits in
that execution. These are subsets of finite sets, hence finite
even if the extensions are described on the full query type.
Call this choice f₀.

To prove compatibility across these extensions we must check
which requests can influence a selection at a reached address.
The variation of the two kinds of packets includes changes of
the seed reply and of the scan answers. These decide **whether**
the visit occurs. All the requests in the common history of
[Signer visit §6](Uniform2754WorkerThreeSignerVisit.md#6-replays-across-invocations)
have the following low bytes.

| Source | Low byte |
|---|---:|
| HT coefficient group | 1 |
| Upper chains including folded columns | 0 |
| HT tips, second tip requests, joins | 0 |
| Judge draw | 4 |
| Lower ring and menu chains | 231 |
| Owner tip and joins | 0 |

For the first two rows use
[Upper inputs §§2–3](Uniform2754WorkerThreeUpperInputs.md#22-groups-of-leaves).
The index terms start at bit 12 or above. The
[draw](Uniform2754WorkerThreeUpperInputs.md#51-one-draw)
has a layer field starting at bit eight. The low twelve bits
for the two HT tip stages and HT joins are 256, 2304 and 512,
and for owner tip and joins 1280 and 1536 by
[Selection §3](Uniform2754WorkerThreeSelection.md).
The [ring and menu](Uniform2754WorkerThreeLowerInputs.md)
start their chain packets with `231+256p`, even at the initial
seed use at row 45. The owner tip uses its own header. This
covers calls on both passes and on a rejected offer.

Now repeat the address induction of Signer visit §6.1 for two
such executions. At a common request the answer equality used
in that induction holds by the table above. At HT3 the initial
pair of key words is the same. At each lower HT the address
also fixes the needed higher leaf and higher tree, hence the
common carry by the preceding induction. At the owner p fixes
the HT0 path and the menu decisions are independent of ticket
captures. All counters and initialized sites in this comparison
are local to their invocations. Therefore a completed one and
a completed zero at an address cannot coexist. The witness
for membership in f₀ gives a zero, so every completed one in
the family is excluded from that set. Every completed zero
is included by construction. This proves compatibility.

The construction permits other choices on unused addresses.
In particular a physical model with a predetermined mask
can prove compatibility by matching its outcomes at reached
addresses. If its sets contain every possible zero above,
f₀ is a componentwise subset. For
[`Joint`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/MomentKeyTail.lean#L12-L15)
this direction of inclusion transfers each upper bound to
f₀ on the same law, by inclusion of the events for each fixed
finite subset. It does **not** by itself transfer the mask
used to compute prices. A supplied mask containing an address
with a completed one would not support the log argument.

## 5. The first present opening

### 5.1 The actual answer and the option table

Let Π be [`point2752`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPPoint2752.lean#L17-L25).
Use the function `v.t` of type [`Carry`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754DrawPExactDraw.lean#L10-L14)
given by τ on the first argument, ignoring the other four.
For usable f define `dec = decoderP Π v f`. Then, on **all**
256-bit inputs A,

    dec A = some A.toFin   if Digest.pick τ A = some p and p ∈ K(f),
          = none           otherwise.                              (6)

Indeed [the P good test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754DrawPDigest.lean#L36-L48)
and [`Digest.good`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752DigestLayout.lean#L15-L30)
use the same four conditions with cutoff `5713·75723 = 432605499`.
On the accepted part apply the coordinate calculation in
[Opening grant §1](Uniform2754WorkerThreeOpeningGrant.md#11-place-route-and-tier).
In [`Digest.layout`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752DigestLayout.lean#L77-L121)
and [the P layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754DrawPLayout.lean#L32-L61)
the combined quotient gives the low token modulo 75723 and
the remaining quotient below 5713. Splitting the latter by
29 gives the rectangle coordinate and the label below 197.
Thus the place, token, route and rank agree. The rearrangement
of the final field and token has no effect on the test.

In the [strong branch of `decoderP`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPOuterDecoderP.lean#L40-L48)
the [posted mask](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPPostedGame.lean#L35-L38)
has [allowed set](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29Sampler.lean#L17-L21)
exactly K(f), so [`check`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754DrawPLaw.lean#L18-L28)
is the conjunction in (6). In the other usable branch
[`good`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalPDraw.lean#L22-L26)
uses [the empty mask](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ExternalRetry.lean#L13-L15)
and tests membership separately in
[`data`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ExternalWideLoss.lean#L20-L22),
whose [`ofFailures`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ExternalWide.lean#L22-L30)
has the same K(f). Finally
[`screened`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnConditional.lean#L43-L45)
returns the input itself on true and none on false.
[`numberOf`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnClassify.lean#L13-L15)
is just `toFin`. No equality to a ticket alone has been used.

Take the following pointwise condition on the option table B.

    B(x,m) = dec (H(msg x m))    for all salts x and messages m.   (7)

One realization is the direct definition by (7). For the
[separate fibre tables](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnDraws.lean#L16-L24)
suppose B is in the support of `ST dec`, fib is in the support
of `SF dec` and the physical answers obey

    H(msg x m) = fib ((x,m),B(x,m)).

This last equality follows for `mergeH G fib B` by
[`frame_msg`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnMessage.lean#L38-L49)
and [`rawReply`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnReply.lean#L19-L26),
and survives further edits off those cells. Then
[`mem_support_tab`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnRandom.lean#L102-L110)
shows that B(x,m) occurs in `decodeLaw dec`, hence has a
nonempty fibre. The same lemma for fib followed by
[`mem_support_unifFiber`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnRandom.lean#L194-L201)
proves (7). In particular when B is present the full physical
answer is fixed by the option. The absent case can have many
possible physical answers.

### 5.2 Identification at issue

Use a compatible usable f, the actual starts of §4 and (7).
Consider a successful issue on m. Write i for its final paid
index. By Signer visit §3, `i < I`. For every j<i the scan
processed exactly one answer Aⱼ. Either `pick` was absent,
the history test skipped its place, or this was a paid miss.
There is no fourth possibility since a success exits and no
rejection halt can occur in an issuing run. By (6), (7) and §4,

    B(xⱼ(m),m) = none                      for j < i,
    B(xᵢ(m),m) = some Aᵢ(m).toFin.

In particular an earlier miss that did not update a bitmap
is still an absent option here. At the final visit all four
actual returns are one.

Take any digest core d with `d.T ≥ I` and line
`d.line r j = r+j` as in
[`params`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/RootEarlyExperiment.lean#L13-L17).
The salts through i are distinct, since any index difference
of absolute value below `2^25` vanishing modulo `2^92` is zero.
In [`ewalk`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnTabs.lean#L96-L106)
start with an empty cache on m. At j through i all earlier
values for m have cached `some none` and the current site is
uncached. This holds initially and the absent branch updates
only its own site. There is fuel at i, so by
[`chosen` and `opening`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnSync.lean#L14-L24),

    chosen d r₀ B m  = some xᵢ(m),
    opening d r₀ B m = some (xᵢ(m), Aᵢ(m).toFin).                  (8)

By [the issue proof](Uniform2754WorkerThreeSignerVisit.md#52-the-only-issuing-branch),
the salt in bₘ is this very xᵢ(m). Reading the option at that
message has identified the digest of the visit which supplied
the bytes. There is no branch assuming that a 27th paid visit
would have been allowed.

### 5.3 Using the posted walk unchanged

On `All`, (8) holds for **every** m. In particular use the
[posted `config`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29External.lean#L34-L43)
with `2^26` attempts, while the actual sign program always
uses `2^25`. The equality extends to cores, even if a player
hashes a message before asking to sign it.

To prove this fix the option table, starts and action sequence.
Compare executions with any two walk lengths at least I. Begin
with the empty core. At a first touch of m, each cache has
no entry on m by [`TInv.untouched`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnEagerInv.lean#L223-L236).
The above induction proves that the two walks make the same
updates and both stop at i, leaving identical **whole** caches.
At any further touch the walk is bypassed. All branches of
[`etouch` and the lookups](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnTabs.lean#L107-L147)
therefore give the same option and the same next core.
[`askHash_ok` and `askSign_ok`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnSync.lean#L25-L43)
renew the respective invariants. Induction includes adaptive
actions with the same continuation on the same response and
the unchanged stopping rules. The two budgets for *public*
actions and signs have not changed. The conclusion also applies
to a single common prefix of two otherwise different runs.

This permits the original walk length in the posted cost proof
if agreement is required only on the filtered physical rows.
Keep the posted law, including its walk length, on **all** its
samples. Use (8) where a kept win needs the link to an actual
issue. No equality of the two unconditional laws or of their
scan costs follows. A proof needing a walk comparison on an
unfiltered source must supply it separately.

## 6. Which log entries the core records

Fix a counted run on a table passing `All`. Use its compatible
usable f, starts and (7). Evaluate the core on the actual
chronological public events of (5), starting empty. For a read
q, apply `askHash` when `frame q = some (x,m)` and leave the
core alone otherwise. For an issue on m use `askSign`. The
whole sign call, including retries, gives one event. The
machine response is `some bₘ`. The auxiliary option is (8).

This defines a mathematical annotation, with no change to the
program. For comparison with a serviced history use exactly its
common prefix, requiring that these same core transitions
occur there. In particular
[`tickAsk` and `tickSign`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverTrace.lean#L73-L97)
take these transitions even on a cached framed read and at a
repeated sign with both budgets available. The annotation
alone does not force the service to deliver the physical
responses. At the prefix preceding a sign, distinguish the
old helpers from the new one. The service can use a current
grant to form its response. The updated helper list is the
one for the next event.

For a processed prefix let Λ be its signing log in increasing
time order. For each entry on m mark its unique salt xₘ and
the full answer gₘ from (8). Then for the resulting core c,

* `IsSignedAt c m x` iff Λ contains a response on m and
  `x = xₘ`. On this branch `(m,some bₘ)` is an actual entry
  and bₘ has salt x.
* `c.sd` is the reverse list of the gₘ at the first entries of
  distinct messages. Equal digests from different messages
  contribute separate entries. For each p the gathered set is
  exactly the set of tickets in Λ at that place.
* A processed read `msg x m` with `B(x,m) = some g` gives
  `(x,m,g) ∈ advSeen c` or `IsSignedAt c m x`. This continues
  through terminal verifier reads.

Indeed substitute (8) in
[the prefix induction](Uniform2754WorkerThreeOpeningGrant.md#2-exactly-the-helpers-of-a-processed-prefix).
By [the player step](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverRaw.lean#L28-L47)
each public sign appends exactly this response to Λ. The filter
imposes `All`, so §1 gives a present response on every message.
Bound (1) pays for imposing the filter. Equation (8) identifies
the salt and digest of each present response.
The previous induction on `sd` now uses the same first entries
as Λ. At a framed read use `frame_msg` and the fourth conclusion
of that induction. Nothing about membership in `sd` alone
certifies a particular m or a physical buffer.

For a place p represented in Λ, choose one of those issues.
[Signer visit §6.3](Uniform2754WorkerThreeSignerVisit.md#63-many-calls-one-selected-packet)
now supplies one selected owner packet for the entire list
at p, including all its prefix examinations. Use each ticket's
own release time, cuts, owner and path in that common tree.
For a place absent from Λ this argument alone supplies no
successful owner reference.

### 6.1 Terminal implication

Here are sufficient descent premises at the terminal prefix.
Let a submitted pair (m,b) have a successful physical verifier.
Write `x = b mod 2^92` and `A = H(msg x m)`. Assume the
framed read of this verification was processed with the above
core, including the case of cache reuse. Use
[Read and Bind](Uniform2754WorkerThreeBytes.md#1-two-statements-to-use-in-descent)
and [the verifier trace](Uniform2754WorkerThreeUpperTrace.md).
With the resulting place p require the following.

1. The actual opposite top operand is `Y_(1−[lf₃≥256])`.
   For the decoder alone equality of the token suffices.
2. The four address tests at p are clear. For example four
   successful calls as in §4 suffice.
3. [The `event` test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalPEvent.lean#L40-L46)
   holds for Π, c.sd and A.toFin. One sufficient path is the conclusion of
   [Lower descent](Uniform2754WorkerThreeLowerDescent.md#1-statement)
   under its release and first-read hypotheses.
4. In the signed case the actual marks, nonces and ordered
   operands determining the quotients in Bind agree with the
   corresponding ones of the issue on m. Here the conclusion
   required is conditional on `IsSignedAt c m x`.

Then the submitted pair is in the actual signing log or there
is a [`Stopped.signal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnSignal.lean#L16-L20)
for either [the strong](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalPStrong.lean#L19-L26)
or [the other usable game](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754FinalPSetOmit.lean#L45-L47)
as appropriate. To prove this, by Read and
[Bytes §5](Uniform2754WorkerThreeBytes.md#5-from-a-bound-operand-to-a-terminal-statement)
the first premise gives `pick τ A = some p`. Use the second
premise in (6) and (7). The processed frame now gives one of
the two alternatives of the last bullet.

If `IsSignedAt c m x` is false then the triple is seen. By
[`from_honest`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnAftermath.lean#L30-L34)
it is not an honest signature in the core. The third premise
is precisely the remaining `covered` test. If signed, the first
bullet supplies bₘ at **this** salt and message, so both buffers
use the same digest, place and profile. Apply Bind with
premise 4 and [the actual issued fields](Uniform2754WorkerThreeSignerSlots.md#7-use-for-binding-a-log-entry).
It gives `b = bₘ`. Hence
[`SigningLog.Contains`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/ShrincsGolf/Security.lean#L65-L70)
holds, contradicting [the freshness test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Alias29ColumnContest.lean#L62-L66)
on a win. This derives the needed implication directly for s,
without instantiating the other submission in `disjoin`.

### 6.2 Where the test lives

In [the retained record](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2754TransportBottomDriverOuterPhysicalRetained.lean#L34-L50)
include `All(sk,oracle U)` in `keep U`. Include any further
required agreement in the same predicate. This is a predicate
of the destination U, evaluated again at W in a coupled
comparison. There is no assumption of invariance of `All` under
that move. The predicate is used in the proof of the reward,
without putting it in the public channel or the driver's
decisions. Use the actual q and the original source law for
[the family](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a5260b9df4abb06ec4d0acdbef39b85aed0f19d2/src/Uniform2752FinalPOuterKeptP.lean#L62-L78).

This proves a path implication. To use it for the amount
bound, still supply the installed distribution, the joint
laws of the **chosen** failure sets, compatibility on retained
tables, identification of the public key and menu, and the
history agreement or its charge. In particular one needs
(7) on the table used for the kept win. Agreement at source
alone will not suffice. Premises 1–4 of §6.1 include substantive
descent and release obligations. The prices and the inequality
from observed wins to kept rewards in
[Adjusted §4](Uniform2754WorkerThreeAdjusted.md#4-a-sufficient-condition-for-the-p-comparison)
remain separate. No positive cell or numerical win bound is
certified by this note.
