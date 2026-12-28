# The four rows of a paid visit on the redesign signer (2,752)

This is the paper argument for item (d) of the redesign route: the four-block product in
`FreshRecord` / `SharedRecord` ([PhysStages](../../src/Uniform2752PhysStages.lean)). On the
older route the same object is the first half of `RowsCover`
([FreshFromQuotes](../../src/Uniform2752FreshFromQuotes.lean)). It is about the *construction* of
the rows. The stage laws that price them, (e) and (f) (`StageLaws`, `PrefixFacts`), are a separate
input and are not argued here. Section 6 says what the composition "frame = `Plan.frame`" still
needs on top of this.

Status: paper only. Nothing here is in Lean yet. Section 7 lists the Lean plan.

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

**Regions.** Let `Q` be the finite set of oracle queries (full packets, including the callback
channel) and `W = BitVec 256`. For stage `k` and address prefix `α`, let `Rₖ(α) ⊆ Q` be the
queries whose header names stage `k`'s tree family and whose position field is `α`. Write
`αₖ(p)` for `d`, `(c,d)`, `(b,c,d)`, `p` at `k = 3, 2, 1, 0`, which is `PhysSelect.addrEq`. Write
`C ⊆ Q` for the common queries: seed, key and public build, digest tape. These are locked at every
level.

**Lock rule** ([Image §5](FSOwnerImage2752.md)). The locked set at `x` is `C` together with
`Rₖ(αₖ(q))` for every record `(q, s) ∈ fs` and every stage `k` that `q` reached, that is, `k` from
3 down through its failure stage `s`. Unreached lower searches are not locked. `refresh n j h x
(a, ω)` writes `ω` on the unlocked queries and keeps `x` on the locked ones. Here `Ω = Q → W`, and
the locked coordinates of `ω` are ignored.

**Blocks.** By (I3) below, the regions `R₃(α₃ p)`, `R₂(α₂ p)`, `R₁(α₁ p)`, `R₀(p)` are pairwise
disjoint. Let `Rest` be the complement of their union in `Q`. Set

    B₃ = (R₃(α₃ p) → W) × (Rest → W),   B₂ = R₂(α₂ p) → W,
    B₁ = R₁(α₁ p) → W,                  B₀ = R₀(p) → W,

and let `e` split a function along this partition of `Q` (`Equiv.sumArrowEquivProdArrow`, four
times). `Rest` is carried in `B₃` as an extra coordinate that no stage reads (Lemma A). It changes
no stage mean, because the stage laws are expectations and an ignored independent factor
integrates out.

**Stage functions.** Define `d₃ ok₃ … d₀ ok₀` by running the image's paid path from the `Paying`
state that `live_history'` produces (pc `0x13c0`) on the tape `refresh x (a, ω)`, for any `ω` with
`e ω` the given blocks. `dₖ` is stage `k`'s call charge and `okₖ` says whether it reached its
success exit. Lemma A shows these do not depend on the choice of `ω`. `back` is the retry state
after the first failing stage (Section 6).

## 3. Lemma A (dependence order)

*Stage `k`'s run is the same for any two `ω` that agree on `R₃(α₃ p) ∪ … ∪ Rₖ(αₖ p)`. This covers
its HASH calls, their answers, its debit, its outcome and the machine state at its exit.*

Induct over the attempt's HASH calls in time order. Between calls the machine is deterministic
(I5). By (I1) the calls of stage `k` come after those of every stage `k' > k`. By (I2), each such
call queries `C`, which is locked, or `R_{k'}(α_{k'} p)` for some `k' ≥ k`, so its answer is
`x(q)` if `q` is locked and `ω(q)` otherwise. Either way the answer is determined by `x` and `ω`
on the listed regions. So the whole prefix of the attempt through stage `k` is too. In particular
`d₃, ok₃` depend on `b₃` only, `d₂, ok₂` on `b₃ b₂`, and so on, which is the `Visit4` shape. The
`Rest` coordinate is never read: it is outside every region the attempt queries, and outside `C`.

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

Take `q` from Lemma B(ii). By (I4), HT stage `k ≥ 1` is a function of its address `αₖ`, of `C`, and
of the oracle on its region and on the regions of the HT stages above it. All of these agree with
`q`'s run: same addresses, locked equal values, and, by induction from `k = 3` down, the same
upstream outputs. So the run is `q`'s successful run: it succeeds with the same debit, and that
debit is at most the stage cap `hard k`. The owner is never replayed, since `i < 3` and stage 0 is
always in the fresh tail.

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
  across launches" ([Redesign](FSOwnerRedesign2752.md), *Exact log*, item 1). An HT stage reads no
  digest field other than its address.
* **(I5) One answer per call.** The machine is deterministic between HASH calls (`Steps`), and each
  call is one single-block query (`Call.one`).
* **(I6) Charge.** `dₖ` is the stage's charged work. The caps give `hard k`. This is (a)'s
  business; (d) only needs `dₖ` to be a function of the blocks, which Lemma A gives.

**Known risk to (I2): cross-region reads.** The 26 December finding on the old route was that a
stage reads a carry leaf lying in the tree that the *next* stage searches. If that read survives in
the redesign image, then stage `k` reads a cell of `R_{k−1}(α_{k−1} p)`. Lemma A then fails for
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

Which case applies is a fact about the redesign image's leaf reads that I have not checked. It is
the first thing to settle before the Lean.

**Not (d)'s problem, but adjacent.** The stage laws are pointwise in `x` on `C` and in the locked
cells of other positions (for example shared lower tree paths). The T8 audit's objection — that
`RowsCoverOff` is false where fixed base rows already decide a failure — moves to those laws
unchanged. Also, `redesign_tape`'s `preserves` needs the lock rule to be a stopping rule: a
record's reached stages are decided by the values inside its reached regions and `C`. That is
Lemma A applied to the earlier attempt.

## 7. The composition, and the Lean plan

**Frame = `Plan.frame`.** Take `plans n j h x` with `kind = PhysSelect.kind mark fs` (proved
equal to the image's skip decision by `kind_skip`), with `play a ω = v.attempt (e ω)` from
Section 2, and with `skip` the unchanged state. The frame equation
`step n j h (refresh x (a, ω)) = plan.frame (a, ω)` then splits as follows:

* the skip branch: `live_history'` to `0x1220`, then the restore path;
* the attempt branch: `live_history'` to `Paying`, then Lemmas A–C;
* `back`: the history gains `(p, s)` with `s` the first failing stage. The log keeps `LogInv` by
  `inv_branch` / `inv_owner`, and the bitmap marks keep `Bitmap.inv`.

What is still missing is (I1) at machine level: the paid path from `0x13c0` as four stage runs
with their exits. That is the bulk, and it is where (I2) and (I4) get checked site by site.

**Lean, in order.**

1. Image-free, small: the block equivalence from a four-way partition, and Lemma B from
   `PhysSelect.excluded` / `stratum` plus the lock rule (stated as a function of `fs`).
2. Generic: Lemma A for an abstract oracle program whose calls are region-localized, as a
   statement about `evalWithAnswerFn` on two tapes that agree on the listed regions. Also Lemma C
   from address determinism.
3. Image: (I1)–(I5) as named hypotheses on `SignerLog.image`, discharged later stage by stage.
