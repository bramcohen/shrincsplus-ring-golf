# The give-up row cover restated for the 2,752 visit (T8)

This note restates the one condition left under `gives_up_joint_of_image_off`: `RowsCover` /
`RowsCoverOff` / `RowsCoverScan`. Under `ReadyStrong` it supplies `Gate.fresh_visit`. It is **not**
the count-only `GiveUpJob.Reach.fresh_visit` (see §6). The new
form is meant to be true. The note then sketches why a failing place at a ready table is covered by
one visit sample of four rows. It builds on [SignerRowsCover2752](SignerRowsCover2752.md), cited as
RC, and on [GiveUpReach](Uniform2754WorkerThreeGiveUpReach2752.md), cited as GR. GR §§2–5 is the
detailed construction. This note says how it plugs into the T8 cover.

Status: paper. It was revised on 28 Dec after an independent referee. The structural part is in
Lean: `SignGiveUpCover2752` (statement), `SignRowsReplay2752` (replayed stages never fail on the
frame) and `SignRowsTail2752` (`RowsCover2752` from `ReplayFacts` and one `StageRows` per ready
table). The image facts and the rows are named inputs. There is no unconditional machine result.

## 1. What goes wrong on the old route

`RowsCoverOff` is asked pointwise at every strongly ready table `x`. Its rows are fixed by `x` on
the locked set `lockedRun = base ∪ seed ∪ failed feet`, and it promises failure probability at
most `sumShare < 1.83·10⁻⁶` over the redraw. It also has an off-base disjointness premise
(`FreshFromQuotes2`, the `RowsCoverOff` hypotheses). There are two separate obstacles (CHECKLIST T8,
the 25 Dec audit):

* **The premise can be false.** An overlap off the base, a selected place's foot crossing a failed
  foot outside `base`, makes the disjointness premise fail on that table.
* **The conclusion can be false.** If the premise holds but the locked base rows by themselves force
  a retry for every redraw, then the conclusion fails on that table, since `Visit.le` would bound
  the retry mass by `sumShare`.

On the route as written:

1. **Leaf rows in the base.** The repair in [LoopExitsNote §5](LoopExitsNote.md) freezes shared
   leaf rows in `base`. A frozen twin alone need not force a retry. But it fixes a tree shortage
   event in `x`, which is the second obstacle when it decides the stage. Its measure (`2^-84.49`,
   or `2^-95.47` for the shared layers) has no slot: `eK` is full and `other` takes only
   per-attempt events (second read of §5, item 1).
2. **Bottom-up stopping with a carry-leaf read.** In the bottom-up order (owner, HT0, HT1, HT2), a
   record that fails at stage `l` has already read the carry leaf of layer `l+1`. That leaf lies in
   the tree the *next* stage searches (26 Dec finding). A later place sharing that tree then
   crosses a failed foot outside the base, which is the first obstacle (`FootAvoidsFailedOff`).

## 2. What changes on the 2,752 visit

The 2,752 signer is the redesign. Its paid visit runs in **physical order HT2, HT1, HT0, owner**.
Its selection is E = `select'`, the pick filtered by the exact exclusion `PhysSelect.excluded`, in
Lean [`selectPhys` and `jobPhys`](../../src/Uniform2752PhysJob.lean).
The old `Digest.select` tests `blocked`, and `used` records a shared suffix.
The old job agrees with `jobPhys` on each visit selected by E. Its choices
can differ over the course of the loop, so §6 restates the chain with
`jobPhys`. Three consequences follow:

* **The common cells and the tape.** The common set is GR §2's `G` plus the seed: the key event
  and mark computation, fixed HT3 cells, coefficient and group calls, chain calls, and the deeper
  ring through row 2. The search tips are *not* frozen with their common chain inputs. The digest
  tape is **not** in the lock. The environment is `x = (x₁ : D → W, x₂ : Fin N → W)`. The frame
  installs the fresh digest δ at the current index `i = N − (n+1)`, retains the earlier indices and
  hides the later ones (`prefixHash`). It repaints the outside cells off the lock with `w`.
* **The lock is the reached classes** (GR §3, lock E). These are the entire operand classes of the
  reached blocks, not literally the calls the record made. A failed record `(q, t)` locks
  `F(q,t) = G ∪ ⋃_{t ≤ k ≤ 3} J_k(q)`, where `J_k(α)` is GR §2's block at stage `k` and address
  `α`. Never unreached lower searches. Together with the seed this is `lockedRun s G footPhys fs`.
* **What a selectable place shares** (RC Lemma B, image-free, in Lean `SignRows2752`). Write `i`
  for the tape index `N − (n+1)` and `i₀` for the stratum, with `i₀ = 3` when `stratum fs p = none`
  (GR §4). For `E fs δ = some p`, the blocks `J_k(α_k p)` with `k ≤ i₀` miss the lock
  (`tail_unlocked`). On a fresh place the tail is all four stages. Each block with `k > i₀` belongs
  to a record that *passed* stage `k` there (`upper_locked`). By
  RC Lemma C that stage succeeds again on every repaint (Lean `shared_fails_low`). Only success is
  replayed. The marks, the machine state and the next carry may differ (RC §5).

So no locked cell is one whose test the place still faces. Shared leaf rows need not be frozen.

## 3. The restated cover

`ReadyPhys` is `ReadyStrong` with E in place of `Digest.select`: `good x` (no key event),
`|fs| + k = 26`, `n ≤ N`, and `Established` for E. Every record was made by an attempt at a fuel
no lower than the current one, it selected its place from its older history, and its visit on
`table s x` stopped at the recorded stage.

**RowsCover2752** (Lean `SignGiveUpCover2752.RowsCover2752`). For all `n k fs x` with
`ReadyPhys (n+1) (k+1) fs x`, every `δ`, and every `p` with `E fs δ = some p`, there is a
`v : FreshRetry.Visit (D → W)` such that

    ∀ w, retried (frame jobPhys s n fs (lockedRun s G footPhys fs) x (δ, w)) = 1 → v.fails w.

It has no disjointness premise. Lemma B replaces `FootAvoidsFailedOff`, `FootMissesSeedOff`,
`ScanMissesBase` and `FootAvoidsScan`. The common cells do **not** enter only through `Row.init`.
They can choose the lists, the addresses and the policy of a row. What is needed is uniformity for
each fixed exterior. GR §5 builds each row with `Prefix = (D ∖ Δ) → W`, so `G`, every other block
and the non-draw packets of the row's own block are all prefix. `Row.le` then bounds the scan for
each prefix (`pr_prod_le`), whatever the common words are. The key event's own failure modes are in
`lost`, which `good x` excludes.

## 4. Proof sketch: one visit sample and the inclusion

Fix the data of §3. This is GR §5, which builds **one** `FreshRetry.Visit` on `Ω = D → W` before
`w` is chosen.

**Rows for the fresh tail `k ≤ i₀`** (GR §5, *Draw addresses and policy*, *Complete lists*).

* `Δ` is the entire judge packet class at `α_k(p)`. The header fixes the layer and the position.
  The payload holds two ordered 128-bit arguments, so `size = 2^256` with index `u + 2^128 v`. The
  packet carries **no offer ordinal**. At all six literal call sites, varying counters or phase with
  the operands fixed gives the identical packet, and swapping the operands changes only the
  payload. So distinctness of the scanned addresses comes from the lists, not from the header.
* `split : Ω ≃ Prefix × Table size` is restriction to `D ∖ Δ` and to `Δ`, reindexed by
  `BitVec.toFin`.
* The prefix and fixed data determine every earlier stage and the carry at this launch. Use zero
  for an unreached launch. The policy is the strict policy with unit state, a constant request
  equal to that carry, and `wide = false`. No initialization reads an offer answer.
* `address`: the whole draw bank is split. The non-draw replies are read as a permutation, and the
  old lists are allocated first, bottom up, then the added slots. Repeat-free old lists are
  projected. Off `short` the addresses are the `O = (data k).offers` ordered pairs of the old square
  in scan order. On `short` they are the default first `O` indices. Both are embeddings known from
  the prefix.
* `short` is the union of an **old** shortage test and any within-list repeat in the **enlarged**
  arrays, both tested on the complete slots.

**The certificates** (GR §5, *The two certificates*). Coupling or a scalar loss inequality alone is
not enough. `Visit` needs `first` for row 0 and actual `JoinTails.Cover` data for rows 1–3.

* `first`: the original shortage profile at owner widths 16, 32 and 64 (39, 17 and 27 units of
  `1023/2^46`), plus the repeat union below `2^−91`, is below `39/2^36 ≤ loss 0`.
* `lower j` for `k = j+1`: `Trees.sites j` (255, 247 and 255 sites) with `residueDraw` on the low
  120 bits of the slot factor. Incomplete child slots go in `remainder` (`< 2^−88`), and the repeat
  union goes in `other` (within `2^−86`).

**Rows above the stratum `k > i₀`** (GR §5, *Inclusion*). These still need certificates. Take the
raw `Δ` split, the first `O` indices, strict request zero and `short = False`. The certificate has
empty sites and false exceptional events. The row need not simulate the locked answers. On a
guarded bad-key table, use such rows everywhere.

**Inclusion.** Suppose the frame retries at `(δ, w)`. By RC Lemma C, stages `k > i₀` succeed, so
the first failing stage `t` has `t ≤ i₀` (Lean `shared_fails_low`). On its block the frame sees `w`
itself. Off `short`, compare the first `O` callbacks with `CarryPath.stops`. A cutoff miss or a
carry mismatch spends an offer. A matched refusal also spends one of fourteen refusals, and the
fourteenth is a local zero (GR §1, item 1). A strict acceptance wins even on offer `O`. So failure
requires an exhausted counter, which is `short ∨ stops` at `t`. All events are on the **same**
`w`. The four row splits may differ, and `Visit.le` uses only their marginal bounds. In Lean this
step is `StageRows.covers` (row `idx t`), and `rowsCover_of_tail` assembles the rest.

## 5. Inputs still taken

* **The image facts** (Lean `ReplayFacts`): (I1) the visit is the four-stage paid path, (I2) query
  localization at the table, (I4) the split address determinism (flag from `αₖ`, carry out from
  `α_{k−1}`, RC §5), and the lock missing the message family. (I3), the block disjointness, is GR
  §2's header separation.
* **The rows** (Lean `StageRows`): GR §5 at the redesign caps, using the local premises of GR §1.
* **No new loss is needed on this route.** The old shortages plus the enlarged repeats
  (`< 2^−91`) fit, with the local fourteenth refusal. The old (J1)–(J3) items reduce to GR §5's
  rows and certificates.
* **Early lower reads: none.** RC §6 settles this from the generator. The earlier fallback
  (remainder lock and remap, with a `25·5` pair count) is **withdrawn**. The count is not supported
  for all shapes (see WorkerThreeRefresh), and it is not needed.
* **The readiness transfer.** `ReadyPhys`, `Established` for E, and the `Free` relation of GR §3.
  `preserves` is a permutation at fixed history (GR §§3 and 5), not call localization alone.

## 6. What the 2,752 restatement of the give-up chain then needs

The chain on main (`gives_up_joint_of_image_off`, `GiveUpJob.Reach`, `CandidateJob`) is phrased
with `Digest.select`, `used` and `lockedRun`. There are two routes, and they must be kept apart.
Do **not** equate `RunReach`, the count-only `GiveUpJob.Reach` and `CandidateJob`. The count-only
`Reach` lacks the `Established` premise (GR §4's counterexample).

* **E route, reached classes:** `RunReach` / `RunCovers` with `base = G`,
  `foot p t = G ∪ ⋃_{t ≤ k ≤ 3} J_k(p)` and `full p = foot p 0`. `outside_fail` and `outside_full`
  are GR §2. `fresh_visit` is RowsCover2752 (§3). `ready` is `ReadyPhys`. `RunReach` provides the
  addresses and `RunCovers` accepts `jobPhys`.
  [Uniform2752SelectorReads](../../src/Uniform2752SelectorReads.lean) takes any job `J`,
  so `SelectorReads.keep` uses that job's selector on the new digest. Given
  `TableReach` for the visit and `PrefixReads` on the selected run, `move_eq`
  preserves the actual skip or retry, including the recorded stage, under agreement on
  the new lock and visible tape. `refresh_eq` equates the selectively repainted
  attempt to the comparison frame. `RunReach.toTable` and `prefixReads_of_visit`
  give the two read premises from the stronger address and message bounds.
  The image-specific read premises remain open. `RunJob` and `Gate` still use
  `Digest.select` / `job`. The E route still needs readiness transfer, rates and
  the full moves argument (GR §7 caveat).
* **B route, whole footprint:** the literal `CandidateJob` with lock `G ∪ {seed} ∪ ⋃ U(q)`, plus
  GR §6's implication that exact-log exhaustion implies comparison exhaustion pointwise.
