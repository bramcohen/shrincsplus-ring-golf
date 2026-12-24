# Does the D1 side have Amine's block-fold shape?

Read-only research, 17 Dec 2026. Question: does the D1 proof match the generic
"block-fold" library (`uniform2754/BLOCK_STATE.md`, now [docs/BLOCK_STATE.md](../BLOCK_STATE.md), shared branch commit 84a2bef71;
Amine's draft `Uniform2754BlockFold.lean` on the CH37 working branch, commit fb83f3967).

All file:line refer to files on **the D1 working branch** under
the source directory `src/`, unless the branch is named.
CHAIN_PLAN.md is on the shared branch.

## The reference shape (BLOCK_STATE.md / BlockFold.lean)

Amine's library abstracts the Terminal machine:
- **state** `(k, h, f)` = `Window`; value vector `Vec = CountFee = Bool → ℕ → ℕ` carried between
  blocks (BlockFold.lean:21).
- **arrival step** `incomingWord` / `blockApply u b q F h w = countRun …` (BlockFold.lean:55) —
  applies arrivals `k → k+e+l`.
- **thinning / price** `rate_b(k,e,l,s,h)` (survivors `s ≤ k+e+l`), then `fees`/terminal tariff;
  rounding primitives `up50/dn50` (BlockFold.lean:32-48).
- **fold** `Step`/`Chain`/`Reach` over a list of block kinds `bs = [6,5,4,3,2,1]`, with a
  checkpoint `reach_append` (BlockFold.lean:57-89).

The three D1 lines of CHAIN_PLAN.md (table at CHAIN_PLAN.md:57-59) are **Early complete / last
endpoints** (499.10 µG), **Early gaps** (482.15 µG), **Late loads** (18.02 µG).

---

## Line 1 — Early complete and last endpoints (the Carrier): **YES, a block fold**

This line is the carrier's rolling-day calculation. It is a near-exact instance of Amine's
machine, written over calendar dates instead of load-kinds. It is the one D1 line that fits.

- **State.** `Census = ⟨centers, a, b, c, d⟩` — live count `centers` plus four age buckets
  `a,b,c,d` (`Uniform2754HighSourceRolling.lean:9-15`). This is exactly `Window = (k, x, y, z, …)`:
  `centers = k`, `(a,b,c,d) = f`. Value vector `Table = Census → ℚ` carried between blocks
  (`Uniform2754HighSourceRolling.lean:18`) — the ℚ analogue of Amine's `Vec`.
  (A parallel per-lane carrier uses `F : ℕ → Lanes n → ℚ` keyed by `census z`;
  `Uniform2754ChainRepairPhysicalInduct.lean:24`, `…Grouped.lean:27`.)

- **Arrival step (role of `incomingWord`).**
  `roll (S : Step) (T : Table) : Table := fun z => ∑ p ∈ S.source, T p * entry S p z`
  (`Uniform2754HighSourceRollingRecurrence.lean:42`), where the transition matrix entry is
  `entry` (:41) → `lane` (:7-9) → `advance` (`Uniform2754HighSourceRollingBlock.lean:52`).
  Arrivals live in `Block.fresh`/`Block.early` and are applied by `changed`
  (`…RollingBlock.lean:23`): `centers' = w.survivors`, `a' = w.fresh + w.early`, … This is the
  `k → k+e+l` arrival step. `Step` (menu of `Block`s per census) is `…RollingRecurrence.lean:35`.

- **Thinning / per-block price (role of `rate_b` then `fees`).**
  Thinning is `changed` moving `opened = k+fresh` down to `survivors`, with
  `departures = opened - survivors` (`…RollingBlock.lean:17-23`); the probability-like weight is
  `release e w n = (w.departures.choose n) · (1/512 or 1/256)^n` and
  `localFee = rank·marker·release` (`…RollingBlock.lean:39,42`). That is precisely
  `rate_b(k,e,l,s,h)` — a memoryless survival weight, here closed-form (`choose · p^n`) rather than
  the Terminal table.
  The value-to-tick price (role of `fees`) is `rescale T d p = scale(census p) · T d (census p)`
  (`…Grouped.lean:27`), the terminal tariff `endTariff k h = max (table8 k h) 0`
  (`Uniform2754HighLoadCarrierPaid.lean:77`) over `terminal k h = ⟨k,0,h,0,0⟩`
  (`…HighSourceRolling.lean:19`), and the max-over-exit-state terminal reduction
  `ordered`/`transfer` via `Signed.mix` (`…HighSourceRolling.lean:47,50`) — the analogue of
  BLOCK_STATE's "menu entry = max over exit states".

- **Fold.** The per-block inequality is
  `step : ∀ d ∈ bs, ∀ a, Rolling.roll (L d) (T (d+4)) a ≤ T d a`
  (`Uniform2754ChainRepairPhysicalRollingPrice.lean:43`; lane version `recurring`,
  `…Induct.lean:24`), a **backward** day-by-day recursion `T(d+4) → T(d)`. The block list is
  `bs = datesFrom s = [s, s+4, …, 32]` with terminal day 36
  (`Uniform2754HighLoadCarrierPaid.lean:40`, `calendar s bs`). The fold itself is the induction
  `sweep` over `bs` (`…Induct.lean` `sweep`, around :29), reached through
  `byStep`/`rollingPrice` (`…RollingPrice.lean:23,32`) and assembled per cell in
  `paidOne`/`paidOf` (`Uniform2754HighLoadCarrierPaid.lean:91,110`). Monotonicity-in-vector
  (`rollMono`, `…RollingRecurrence.lean:61`) is Amine's `blockApply_mono`/`step_mono_*`.

- **What does not fit (all minor / coarsenings).**
  - Blocks are indexed by **calendar dates** (arithmetic `s, s+4, …, 32`, terminal 36), not by
    load kinds `b = 6…1`. So `bs` is a dated list, and the step crosses +4 days, not one kind.
  - Value vectors are over **ℚ**, not ℕ; the carrier never needs the signed `up50/dn50` rounding —
    its thinning weight `release` is an exact rational `choose · (1/512)^n`.
  - The carried flag `h` of `(k,h,f)` is **absorbed into the Census** (bucket `b`/`marks`) and into
    the terminal `terminal k h`, not kept as a separate `Bool` lane.
  - `f` is not re-maximised by a "max over windows" at entry; the adversarial entry is `startSet
    H`/`starter` picking the hot-lane start set (`…CarrierPaid.lean:67,86`; `starter`
    `…RepairPhysicalEvaluate.lean:23`).
  - The stopped carrier only changes a shape's **multiplicity** (`n·2^j → n`), reusing the same
    rolling table (`…CarrierPaid.lean:26-28`).

  None of these change the shape: this is BLOCK_STATE's machine with `(k,h,f)=Census`, arrivals in
  `Block`, thinning in `release`, fold over a dated `bs`.

---

## Line 2 — Early gaps (gap16 CompactRows): **NO, not a block fold**

The certified artifact is a **flat precomputed numeric table summed by `decide +kernel`**, with no
state, no per-block kernel and no fold over blocks.

- **State:** none. A table `scheduled : ℕ → ℕ → ℕ` keyed by (width index `k = 0..2`, active load
  `n = 29..73`), 129 nonzero cells (`Uniform2754HighLoadGapPlan.lean:8-49`).
- **Arrival step:** none. `plan k = scheduled k.val` (`…GapPlan.lean:51`).
- **Thinning / price:** none beyond the stored tick figures; the "price" is just
  `ticks plan = 505569700` then `/2^20` (`…GapPlan.lean:53,56`).
- **Fold:** none — a single `decide +kernel` sum (`…GapPlan.lean:53`).
- **What does not fit:** everything. There is no `(k,h,f)` carried across blocks; the geometry that
  would produce these numbers lives in the **unbuilt** physical draft `GapCover.lean`
  (gap sheet: "physical GapCover is an unbuilt draft"; `Uniform2754HighLoadGapCover.lean` is a
  draft). The certified line is a table total, structurally a leaf, not a chain.

---

## Line 3 — Late loads (OldShare / OldGap / guard; hypertrees): **NO, not this block fold**

Two sub-structures, neither a `(k,h,f)` arrivals-then-thinning fold.

(a) **Certified pieces are per-cell projected-price tables**, summed/compared per row:
- `oldShareRow w k n j m` keyed by (width `k`, load `n`, Lean date `j`, class `m : Fin 9`),
  608 cells generated by `Uniform2754HighLoadOldShareTable.py`; per-row and total `≤` fits
  (`Uniform2754HighLoadOldShare.lean:373,397`, conditional).
- `gapPriceSub` table + `gapFits`/`oldGapCovered` by `decide +kernel`
  (`Uniform2754HighLoadOldGapTable.lean:54,58`).
- Dan's `guardTotal` table sum (`HighEndpointTicks.lean:1011`).
These are indexed tables (state is a tuple, but there is **no value vector carried between
blocks**, no arrival step, no thinning kernel, no fold over a block list).

(b) **The underlying model is a hypertree / template enumeration**, not a Window fold:
- a **count recurrence over tree generations/degrees** (`Uniform2754ChainLateProofCount.lean`;
  "rational recurrence" `Profile.evaluate`, `Uniform2754ChainLateProofProfile.lean`) — recursion
  over template *height 2–11* and *degree*, not over day/load blocks;
- **degree-moment bounds** over histories (`…ChainLateProofMoment.lean`,
  `…ChainLateProofDegree.lean`, `…ChainLateProofProfiles.lean`); and
- the top bound is **936 per-row ceiling comparisons** summed to a tick total
  (`…ChainLateProofSwitch.lean`, per ChainLateProof.md:5,13).

- **State:** a template/profile of active-label counts clamped to slots
  (`…ChainLateProofPacked.lean`), not `(k,h,f)`.
- **Arrival step:** none of Amine's form; the nearest is the generation count recurrence
  (`…ChainLateProofCount.lean`), which grows tree routes, not companions `k→k+e+l`.
- **Thinning / price:** per-cell projected prices (OldShare / `endPrice`) and degree-moment
  prices (`…ChainLateProofMoment.lean`); no survival kernel `rate_b`.
- **Fold:** none of the `Reach` form. A row-sum of ceilings (`…ChainLateProofSwitch.lean`).
- **What does not fit:** the whole machine is combinatorial (routes, templates, moments) over tree
  height/degree, not a value vector pushed through arrivals-then-thinning over a block list.

---

## Verdict

**D1 is not uniformly a block fold. One of its three lines is; two are not.**

- **Early complete / last endpoints (the Carrier): yes** — it is essentially Amine's Terminal
  machine already, with `Census` for `Window`, `roll`/`advance` for `incomingWord`, `release`/
  `changed` for the thinning `rate_b`, `rescale`/`endTariff`/`ordered` for `fees`, and
  `recurring`/`sweep` over `datesFrom s` for the fold.
- **Early gaps: no** — a flat `decide +kernel` table total; the would-be fold (GapCover) is unbuilt.
- **Late loads: no** — a hypertree/template enumeration with per-cell price tables; its recurrence
  is over tree generations/degrees, not a `(k,h,f)` block fold.

**Could D1 reuse Amine's library?** Only the Carrier line, and with a genuine but bounded
extension, not as-is:
1. **Generalize the block index** from `bs : List ℕ` of load-kinds to an arithmetic calendar
   (`datesFrom s`, step 4, terminal 36); Amine's `Chain`/`Reach` already take an arbitrary
   `bs : List ℕ`, so the dated list is admissible — but the per-block kernel would need to be a
   function of the date, matching the carrier's `L : ℕ → Step`.
2. **Value vectors over ℚ** (carrier) vs ℕ (Amine). Either generalize `Vec` to an ordered
   semiring, or keep two instances. The carrier does not need `up50/dn50`.
3. **State = `Census` with 4 age buckets** and a **closed-form rational thinning weight**
   `release = choose · (1/512)^n`, in place of the Terminal lookup table `rate_b`. Amine's
   `blockApply`/`Step` are stated via `countRun`/`TaggedCount`; the carrier instance would supply
   `roll`/`rollMono` as the concrete `blockApply`/`blockApply_mono`.
4. **Entry vector** is `startSet H`/`starter` (hot-lane start set), not `rootMix` Binomial; and the
   stopped-carrier multiplicity quotient `n·2^j → n` is carrier-specific top-of-signature work.

The **gaps** and **late** lines would not reuse the library at all as currently certified: they are
a table sum and a tree-moment enumeration respectively. If those lines are ever rebuilt physically
(GapCover; a history-cover for late), the question should be re-asked of the rebuilt artifacts.

### Evidence vs. conjecture
- **Evidence** (read directly): all file:line above; the carrier's `roll`/`entry`/`lane`/`advance`/
  `changed`/`release`/`rescale`/`ordered`/`recurring`/`sweep`/`paidOf`; GapPlan's `scheduled`/
  `summed`; OldShare/OldGapTable tables; ChainLateProof.md's description of the count recurrence and
  936-row sum.
- **Conjecture** (not compiler-checked here): that the carrier instance would slot into Amine's
  `Reach`/`Chain` after the four extensions — Amine's file is itself an untested `sorry` draft
  (BlockFold.lean:1), so the fit is structural, not verified. The late model's non-fit is argued
  from ChainLateProof.md plus the table files; I did not read every `ChainLateProof*` module.
