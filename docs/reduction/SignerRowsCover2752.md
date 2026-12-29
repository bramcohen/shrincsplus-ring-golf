# The four rows of a paid visit on the redesign signer (2,752)

This is the paper argument for item (d) of the redesign route: the four-block product in
`FreshRecord` / `SharedRecord` ([PhysStages](../../src/Uniform2752PhysStages.lean)). On the
older route the same object is the first half of `RowsCover`
([FreshFromQuotes](../../src/Uniform2752FreshFromQuotes.lean)). It is about the *construction* of
the rows. The stage laws that price them, (e) and (f) (`StageLaws`, `PrefixFacts`), are a separate
input and are not argued here. Section 6 says what the composition "frame = `Plan.frame`" still
needs on top of this.

Status: paper, revised on 28 Dec after an independent referee. The structural steps are in Lean:
`SignRows2752`, `SignRowsRun2752`, `SignRowsStages2752` and `SignRowsReplay2752`. The image
execution and simulation remain open. Section 7 has the details. The detailed block and row
construction is [GiveUpReach](Uniform2754WorkerThreeGiveUpReach2752.md) §§2–5, cited as GR.

## 1. What is asked

For a plan `p : Plan H Ω`, a digest `a` and its width `w`, (d) asks for finite nonempty types
`B₃ B₂ B₁ B₀`, a bijection `e : Ω ≃ B₃ × B₂ × B₁ × B₀` and a `Visit4 v` such that

    ∀ ω, p.play a ω = v.attempt (e ω).

`Visit4` fixes the dependence order. Stage 3 (HT2, failure stage `third`, address `d`) sees only
`b₃`. Stage 2 (HT1, `second`, `(c,d)`) sees `b₃ b₂`. Stage 1 (HT0, `first`, `(b,c,d)`) sees
`b₃ b₂ b₁`. The owner (stage 0, the full place) sees all four. `attempt` charges the debits of the
reached stages, plus 154 on issue, and retries with `back` unless all four succeed.

For a shared digest at stratum `i`, `SharedRecord` also asks `Replayed` (item (g)): every stage
`k > i` succeeds on every block, with debit at most `hard k`. Since `e` is a bijection, the uniform
mean over `Ω` is the uniform mean over the product. That is all the stage laws use.

The old `RowsCover` asked for one covering `FreshRetry.Visit` of the retry event, together with
its failure bound. On the redesign route that bound moved into the per-stage laws. What is left for
(d) is purely structural, and it is what this note constructs.

## 2. The rows

Fix the level `(n, j, h)`, a ready tape `x`, the history `fs = hist n j h x` (only failed records,
`|fs| = j`) and a digest `a` with `pick mark a = some p` and `¬ PhysSelect.excluded fs p`.

**Regions.** Let `Q = D` be the finite set of outside oracle queries (full physical packets) and
`W = BitVec 256`. Write `αₖ(p)` for `d`, `(c,d)`, `(b,c,d)`, `p` at `k = 3, 2, 1, 0`, which is
`PhysSelect.addrEq`. For stage `k` and address `α`, `Rₖ(α)` is GR §2's block `J_k(α)`, taking whole
operand classes:

* for an HT stage, its tips (single and double), second tips and joins at the tree `α`, and the
  judge layer `k` at `α`;
* for the owner, the quarter and half ring rows at all degrees, the owner tips and joins, and judge
  layer 0 at `p`.

*(Revised.)* The common set `C` is GR §2's `G` plus the seed: the key event and mark computation,
fixed HT3 cells, coefficient and group calls, chain calls including secret-derived starts, and the
deeper ring through row 2. Group and chain calls are common and are not part of a region. The search
tips are **not** frozen with their common chain inputs. `C` is locked at every level. The **digest
tape is not in `C`.** It is a separate tape, described next.

**Tape and lock rule** ([Image §5](FSOwnerImage2752.md), GR §3). *(Revised.)* The environment is
`x = (x₁, x₂)`, with outside answers `x₁ : D → W` and a digest tape `x₂ : Fin N → W`. The locked set
at `x` is `C` together with `Rₖ(αₖ(q))` for every record `(q, s) ∈ fs` and every stage `k` that `q`
reached, that is, `k` from 3 down through its failure stage `s`. Unreached lower searches are not
locked. The refresh at fuel `n+1` installs the fresh digest δ at the current index
`i = N − (n+1)`. It repaints the unlocked outside cells with `ω` and keeps `x₁` on the locked ones.
The comparison oracle `prefixHash` retains the tape below `i` and hides the later indices. Here
`Ω = D → W`, and the locked coordinates of `ω` are ignored. So δ can vary between skip and pay with
`x` and `ω` fixed. A digest tape inside `C` would leave the refresh no δ input.

**Blocks.** By (I3) below, the regions `R₃(α₃ p)`, `R₂(α₂ p)`, `R₁(α₁ p)`, `R₀(p)` are pairwise
disjoint. Let `Rest` be the complement of their union in `Q`. Set

    B₃ = (R₃(α₃ p) → W) × (Rest → W),   B₂ = R₂(α₂ p) → W,
    B₁ = R₁(α₁ p) → W,                  B₀ = R₀(p) → W,

and let `e` split a function along this partition of `Q` (`Equiv.sumArrowEquivProdArrow`, four
times). `Rest` is carried in `B₃` as an extra coordinate whose redraw no stage reads (Lemma A). As
sets `C ⊆ Rest`, but `C` is locked, so its cells are read from `x`. It changes no stage mean, because the stage laws are expectations and an ignored independent factor
integrates out.

**Stage functions.** *(Revised.)* Fix δ = `a` (the digest of `PhysPlan`), the paid entry and the
live prefix up to `Paying` that `live_history'` produces (pc `0x13c0`). Define
`d₃ ok₃ … d₀ ok₀` by running the image's paid path from there on the frame tape of
`refresh x (δ, ω)` (the outside cells repainted, δ at `i`), for any `ω` with `e ω` the given
blocks. `dₖ` is stage `k`'s call charge and `okₖ` says whether it reached its success exit. The
`Visit4` fields are total. For a stage the run does not reach (after an earlier failure) put
`dₖ = 0` and `okₖ = false`, or take total abstract stages as in `SignRowsStages2752`. Lemma A shows
these do not depend on the choice of `ω`. `back` is the retry state after the first failing stage
(Section 6). On issue `back` is unused, and any fixed value of `H` (for example the history `h`)
may be returned.

## 3. Lemma A (dependence order)

*Stage `k`'s run is the same for any two `ω` that agree on `R₃(α₃ p) ∪ … ∪ Rₖ(αₖ p)`. This covers
its HASH calls, their answers, its debit, its outcome and the machine state at its exit.*

Induct over the attempt's HASH calls in time order. Between calls the machine is deterministic
(I5). By (I1) the calls of stage `k` come after those of every stage `k' > k`. By (I2), each such
call queries `C`, which is locked, or `R_{k'}(α_{k'} p)` for some `k' ≥ k`, so its answer is
`x(q)` if `q` is locked and `ω(q)` otherwise. Either way the answer is determined by `x` and `ω`
on the listed regions. So the whole prefix of the attempt through stage `k` is too. In particular
`d₃, ok₃` depend on `b₃` only, `d₂, ok₂` on `b₃ b₂`, and so on, which is the `Visit4` shape. The
redraw on `Rest` is never read. As sets `C ⊆ Rest`, but `C` is locked, so every read of a cell of
`C` returns `x` and not `ω`. The other cells of `Rest` lie outside every region the attempt queries.

## 4. Lemma B (which rows are fresh)

This is image-free and follows from `PhysSelect`.

*If `kindOf fs p = .fresh w`, all four regions of `p` are unlocked. If `kindOf fs p = .shared i w`
then (i) for `k ≤ i`, `Rₖ(αₖ p)` is unlocked; (ii) for `k > i` there is a record `(q, s) ∈ fs`
with `α_k(q) = αₖ(p)` that passed stage `k`, so `Rₖ(αₖ p) = Rₖ(αₖ q)` is locked with the values
`q` saw.*

**Fresh.** `stratum fs p = none` says no record shares `d`. Address prefixes nest
(`α₃ ⊑ α₂ ⊑ α₁ ⊑ α₀`), so no record shares any `αₖ(p)`. Records lock only regions at their own
addresses, so none of `p`'s regions is locked. (The other locked regions are disjoint from them
by (I3).)

**Shared at `i`.** The definition of `stratum` gives a record `q` sharing `α_{i+1}(p)`, hence every
`αₖ(p)` with `k > i`. No record shares `αᵢ(p)`. For `i ≥ 1` this is the definition of `stratum`
again. For `i = 0`, a record at `p` itself would make `p` excluded, since `addrEq s p p` holds at
every stage. Sharing a finer prefix implies sharing a coarser one, so no record shares any `αₖ(p)`
with `k ≤ i`, and (i) holds as in the fresh case. For (ii),
let `s` be `q`'s failure stage. If `s ≥ i+1` then `addrEq s p q` holds, since `q` shares `α_s`,
and `p` would be excluded. So `s ≤ i`, and `q` reached and passed every `k > i`. Its regions there
are locked by the lock rule, and they still hold the answers `q` saw, because locked coordinates
are never refreshed.

## 5. Lemma C (replay, item (g))

*For a shared digest at stratum `i` and `k > i`, `okₖ = true` and `dₖ ≤ hard k` on every block.*

Take `q` from Lemma B(ii). By (I4), the *search* of HT stage `k ≥ 1` is a function of four things:
its address `αₖ`, `C`, the oracle on its own region and the regions above it, and its incoming
carry. The search here means its choices, its success flag and its result. The incoming carry of
stage `k` is the carry out of stage `k+1`. That carry is fixed by `αₖ`, since the stage above reads
the lower marked leaf, whose position is part of `αₖ`. So for `k > i`, by induction from `k = 3`
down, the incoming carry and the search agree with `q`'s run, and stage `k` succeeds as `q`'s did.

The whole run does **not** agree in general. A replayed stage reads the lower marked leaf
(`generators/ht3_image_2752.py`, the leaf and mark reads; `generators/sign_image_2752.py`,
`reveal` and `path`). So its machine state at exit, the mark buffers it writes, and, at the lowest
replayed stage `k = i+1`, the carry it passes down depend on `α_{k−1}(p)`, which need not equal
`α_{k−1}(q)`. Probes on the redesign image confirm this. Changing the leaf in the same HT0, HT1 or
HT2 tree gave the same ordered call counts (13,369, 11,101 and 13,369), the same 12 triples per
first group, and different mark buffers. Lemma C needs only `okₖ = true` and `dₖ ≤ hard k`. The
debit bound is the stage cap (I6) applied to `p`'s own run, not equality with `q`'s debit. The
owner is never replayed, since `i < 3` and stage 0 is always in the fresh tail.

In Lean (`SignRowsReplay2752`, `ReplayFacts`) the hypothesis is accordingly split. `ok3`, `ok2`
and `ok1` say the flag of stage `k` is fixed by `αₖ` and the incoming carry. `carry3` and `carry2`
say the carry out of stage `k` is fixed by `α_{k−1}`. Whole stage programs are never equated.

## 6. Image facts used, and where the construction can fail

* **(I1) Stage order and exits.** From the `Paying` state at `0x13c0` the paid path runs HT2,
  HT1, HT0, owner in this order. Each stage ends at its success exit or at a failure exit that
  goes through its record site to retry at `0x1450`. The `first` and `owner` record sites are the
  log appends `inv_branch` (`0x8cd8`) and `inv_owner` (`0x8ce8`). The `third` and `second` marks
  are the bitmap stores. All four succeeding leads to issue. On main: the history end
  (`live_history'`) and the two log appends. Not on main: the stage runs themselves.
* **(I2) Query localization.** Every HASH query issued in stage `k` of the attempt at `p` lies in
  `Rₖ(αₖ p) ∪ C`, or in a region `R_{k'}(α_{k'} p)` with `k' > k` (rereading an upstream cell).
  This is the ECALL-site list of [Image §5](FSOwnerImage2752.md) (`ownerSites` and the lower
  sites), together with header decoding at each site.
* **(I3) Region disjointness.** `Rₖ(α) ∩ R_{k'}(α') = ∅` unless `(k, α) = (k', α')`, and
  `Rₖ(α) ∩ C = ∅`. This is the header argument of [Owner coupling §1](FSOwnerCoupling2752.md)
  (`fresh_positions`, `upper_unique`, the Ring trace low bytes).
* **(I4) Address determinism of the HT stages.** "Higher choices at a fixed address still agree
  across launches" ([Redesign](FSOwnerRedesign2752.md), *Exact log*, item 1). An HT stage's search
  reads no digest field other than its address. Its exit work also reads the lower marked leaf,
  that is `α_{k−1}`: the marks, `path`, `reveal`, and the carry it passes down. So (I4) is two
  statements: the success flag is fixed by `αₖ` and the incoming carry, and the carry out is fixed
  by `α_{k−1}`. See §5.
* **(I5) One answer per call.** The machine is deterministic between HASH calls (`Steps`), and each
  call is one single-block query (`Call.one`).
* **(I6) Charge.** `dₖ` is the stage's charged work. The caps give `hard k`. This is (a)'s
  business; (d) only needs `dₖ` to be a function of the blocks, which Lemma A gives.

**Known risk to (I2): cross-region reads.** The 26 December finding on the old, bottom-up route
was that a stage reads a carry leaf lying in the tree that the *next* stage searches. In the
redesign's top-down order that carry comes from the stage above, which has already run, so the
read lands in an earlier region. The risk that remains is a stage reading a cell of a *lower*
region before that stage runs (see [SignerGiveUpCover2752](SignerGiveUpCover2752.md) §2). The paragraph
after the two repairs settles this: there is none. If such a read did exist in the image, then stage `k` reads a cell of `R_{k−1}(α_{k−1} p)`. Lemma A then fails for
header-based blocks, because stage `k` would see part of `b_{k−1}`. There are two repairs, both
keeping `Visit4`:

1. *Static cells.* If the cross-read set `Xₖ(p)` is determined by the address alone (a fixed leaf
   position), move it into the earlier block: `B'ₖ` gets `Rₖ ∪ Xₖ` and `B'_{k−1}` gets
   `R_{k−1} \ Xₖ`. Lemma A then holds. The price is on the law side. Stage `k−1`'s law must now
   hold for every value of the cells in `Xₖ`, and that is exactly the remainder-remap ruling of 26
   December (lock `r mod CT`, the remap `r + CT·((k + b) mod m_r)` is a permutation). It is not a
   (d) matter.
2. *Adaptive cells.* If the cross-read position depends on answers, replace the region blocks by
   transcript blocks for the affected stages: `Bₖ` is the answers to stage `k`'s first-time queries
   in issue order, padded to the stage's call cap by extra dummy coordinates (`Ω = (Q → W) ×
   (Fin N → W)`, ignored by `refresh`). The map from `ω` to the blocks plus the unread rest is a
   bijection by induction on the calls: fixing the answers so far fixes the next query. This is the
   "unread cells remain product uniform" step of [Owner coupling §1](FSOwnerCoupling2752.md). It
   needs a per-stage bound on HASH calls, which the cycle caps give.

Either repair would also need a residual product law and conditional price proofs. Neither is
needed for this top-down launch.

**Settled from the generator (28 Dec): no early lower read, so no repair is needed.** This is read
from `generators/sign_image_2752.py`. The redesign changes caps, sites and the log, not the launch.

* *Order.* `attached` runs `path(a, 3)`, then for `l = 2, 1, 0`: `tree(l)`, the result test
  (retry, reject), `path(a, l)` and `reveal(a, l+1)`, then `ring`. That is HT2, HT1, HT0, then
  ring and owner (also [Owner order §1](FSOwnerOrder2752.md)).
* *What each HT stage queries.* `tree(l)` is called with tree id `mem[4320] >> SHIFT[l]`, where
  `SHIFT = [9, 19, 28, 37]`. Since `4320` holds the packed coordinates, that id is `(b,c,d)`,
  `(c,d)`, `d` for `l = 0, 1, 2`, that is, `α_{l+1}(p)`. Its only callback is `offer(l+1)`
  (`shared`). The offer packet is `word0 = (mem[4328+8l] << 12) | (4 + l·256)` and
  `word1 = mem[4320] >> SHIFT[l]`, so `offer(l)` is keyed by `p`, `(b,c,d)`, `(c,d)`, `d` for
  `l = 0..3`. Stage `k = l+1` therefore queries `tree(l)` packets at `αₖ(p)` and `offer(k)`
  packets at `αₖ(p)`, plus the common group and chain cells. *(Revised.)* "Two families" is not
  literal packet accounting. The tree calls comprise single and double tips, second tips and joins.
  The owner comprises both ring classes, the owner tips and joins, and the judge. So `Rₖ(α)` is GR
  §2's `J_k(α)` as above, with the group and chain calls in `C`. GR §2 gives the header separation:
  equal block coordinates force equal `k` and `αₖ`, and `G` and the seed miss the blocks.
* *The carry.* A stage's acceptance target is read from RAM: the `path` and mark buffers that the
  stage above wrote (`reveal` copies retained marks and issues no HASH). The owner's target is the
  opposite HT0 tip. So the 26 December carry-leaf read is, in this launch, a RAM read of an
  *earlier* stage's output. It is not a query into an unreached region.

So header blocks `Bₖ = Rₖ(αₖ p) → W` satisfy Lemma A as stated, and neither repair above is
needed. What remains for (I2) is a site-level check on the image (Lean): every HASH site reached in
stage `k` builds a packet of `J_k(αₖ p)` or of `C` from these registers. GR §2 does the induction
on paper (`outside_fail`). For the owner the check is the `ownerSites` list of
[Image §5](FSOwnerImage2752.md).

**Not (d)'s problem, but adjacent.** The stage laws are pointwise in `x` on `C` and in the locked
cells of other positions (for example shared lower tree paths). The T8 audit's objection — that
`RowsCoverOff` is false where fixed base rows already decide a failure — moves to those laws
unchanged. Also, `redesign_tape`'s `preserves` needs the lock rule to be a stopping rule: a
record's reached stages are decided by the values inside its reached regions and `C`. *(Revised.)*
Call localization (Lemma A on the earlier attempt) gives only that the decision is a function of
those cells. `preserves` itself is the two-exchange argument of GR §7, by
[`Refresh.refreshMean`](../../src/Refresh2752.lean). First δ is exchanged with the current tape
word, then the outside coordinates off the keep set chosen by the new δ. The mean is unchanged, and
the old prefix weight is constant on the `Free` class of GR §3. The list permutation of GR §5 is a
different step: it builds the rows inside one fresh sample, and it is not the `preserves`
argument.

## 7. The composition, and the Lean plan

**Frame = `Plan.frame`.** Take `plans n j h x` with `kind = PhysSelect.kind mark fs` (proved
equal to the image's skip decision by `kind_skip`), with `play δ ω = v.attempt (e ω)` from
Section 2, and with `skip` the unchanged state. *(Revised.)* "Unchanged state" means that `H` is
taken to be the failed history, which a skip does not change. If `H` carries more state, `skip`
must be the actual skip successor of the next item. The frame equation
`step n j h (refresh x (δ, ω)) = plan.frame (δ, ω)`, with δ on the separate tape at `i`, then
splits as follows:

* On a skip, [skip_frame](../../src/SignLogSkipFrame2752.lean) ties `PhysSelect.kind`,
  `Refresh.frame` and the physical loop to the current scan of `SignerLog.image`. A direct
  `pick = none` takes two instructions after the target comparison and needs no history
  reads. An excluded pick also runs the history check and restores the saved registers.
  Both paths issue only the digest query, charge one block, keep the failed history and
  slot count, and update the tape at the current index.
  [SkipRun.again and SkipRun.rejected](../../src/SignLogSkipRun2752.lean) give the next live
  state or the final failure after three more instructions. `skipped_suffix` composes this
  through exhaustion when every remaining selection is empty.
* the attempt branch: `live_history'` to `Paying`, then Lemmas A–C;
* `back`: the history gains `(p, s)` with `s` the first failing stage. The log keeps `LogInv` by
  `inv_branch` / `inv_owner`, and the bitmap marks keep `Bitmap.inv`.

What is still missing is (I1) at machine level: the paid path from `0x13c0` as four stage runs
with their exits. That is the bulk, and it is where (I2) and (I4) get checked site by site.

**Lean, in order.**

1. Image-free, small (done, `SignRows2752`): the block equivalence from a four-way partition, and
   Lemma B from `PhysSelect.excluded` / `stratum` plus the lock rule (stated as a function of `fs`).
2. Generic (done, `SignRowsRun2752`): Lemma A for an abstract oracle program whose calls are
   region-localized, as a statement about `evalWithAnswerFn` on two tapes that agree on the listed
   regions.
3. Stage programs (done, `SignRowsStages2752`, `SignRowsReplay2752`): the paid path as four
   `OracleComp` stages, `Ordered` and the `Visit4` from (I2) and (I3), and Lemma C for flags and
   carries only on the actual frame tape. (I1)–(I4) are named hypotheses (`Local`,
   `ReplayFacts`).
4. The skip successor is proved above. The paid path still needs (I1) at machine level and
   the site checks for (I2)/(I4), including the six local-zero exits on callback result 4
   (GR §1, item 1).

*Transport note.* `Stages.staged` and `rows_visit` are stated on an unrestricted redraw
`Query → W` with `paint` over all queries. The frame redraws only `D → W`, and the table is its
extension `extend D ∅`. To use `rows_visit` on the frame, transport along the inclusion of `D`: take
the regions inside `D`, and note that off `D` the extension is constant. Alternatively, restate
`staged` on `D → W` with `frameTape`, as `SignRowsReplay2752` already does for the replay half.
The two versions must not be conflated.
