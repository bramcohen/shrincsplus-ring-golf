# Vacuity audit: H1 heavy retained chain (`heavy_of_retained`, `Marked*`, `LargeSweep*`)

Audit against `main` at `0e72c7a86b73a1f0f56e70068d9093b12bdad321`, checking the H1
heavy-retained Lean chain on a worker branch at
`ef576b2410c1d09f9b985e48d114f26c32f65885` (`109` added `src/Uniform2752Large*.lean`
and `src/Uniform2752Marked*.lean` modules together with
`docs/reduction/RetainedH12752.md`) against the actual 2,752-byte ticket and
history construction (`src/Alias29ContactsDraw.lean`,
`src/Alias29ContactsEvents.lean`, `src/Alias29ContactsRepair.lean`,
`src/Uniform2752LargeCut.lean`, `src/Uniform2752HeavyBillParts.lean`), the
physical interface note `docs/reduction/LargePhysical2752.md`, the arithmetic
referee check `docs/reduction/Uniform2754WorkerThreeRetainedH12752.md`, and the
paper specifications `docs/reduction/DeepSweep.md`,
`docs/reduction/DeepFirstInterval.md`, `docs/reduction/DeepMiddle.md`,
`docs/reduction/DeepJointCensus.md`, `docs/reduction/DeepFinal.md`, and
`docs/reduction/Uniform2754WorkerThreeEarlySites.md`.

Whereas `docs/reduction/Uniform2754WorkerThreeRetainedH12752.md` audits the
arithmetic and integer tables, this audit checks **every physical, scheduling,
and history input that remains an open hypothesis or unbridged internal
interface** for:

1. **Satisfiability** on the actual 2,752 uniform ticket law (`Ticket`,
   `Bucket q`, `prob q`, `Event.regular`, `deepAt`),
2. **Lean binder fit** (whether the Lean types and quantifiers match what a
   physical producer can supply),
3. **Circularity / hidden assumptions** (whether any premise assumes what it
   should prove or smuggles an unproved independence, conditioning, or signed
   upper-bound step), and
4. **Producer coverage** (which obligations already have a Lean producer on
   `main` or on `ef576b2410`, and which have **no producer yet**).

---

## Summary verdict

* **Hygiene and endpoint alignment:** Across all `109` added `.lean` files on
  `ef576b2410c1d09f9b985e48d114f26c32f65885`, there are **zero** banned tokens
  (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`,
  `extern`, `unsafe`, `elab`, `macro`, `syntax`, `initialize`, `#eval`; only
  `decide +kernel` is used for finite rational/integer tables). The conclusion of
  `LargePort.heavy_of_retained` (`src/Uniform2752LargeRetained.lean:18`),
  `10^6 * largeBill coreHeavy ≤ 71358/100`, is **definitionally equal (`rfl`)**
  to the `hH1` hypothesis of `Narrow.security_images2752_rankStep`
  (`src/Uniform2752FinalPProductRootCostV5N.lean`) and
  `HeavyBillParts.hH1_of_inputs` (`src/Uniform2752HeavyBillParts.lean:77`).
* **Non-circularity:** There is **no circularity** anywhere in the chain.
  `LargePort.direct` (`src/Uniform2752LargeDirect.lean:18`) sets the price slots
  `regular`, `early`, `middle`, `spill`, and `lastTicks` to the literal `prob q`
  values so `Physical direct` holds by `le_rfl`, pushing the four probability
  inequalities cleanly into `Pointwise`. Then `Uniform2752Marked*` proves all six
  single-ticket and joint-overlap rates on the true `Ticket` cardinality
  (`physical_counts` in `src/Uniform2752MarkedPhysical.lean:28`, with zero open
  premises), discharging all three exceptional spills (`sweepCharge`, `spillS`,
  `middleSpill`) and reducing `hH1` to the four physical hypotheses of
  `heavy_of_retained`.
* **Satisfiability of top-level and mid-level interfaces:** All **four** open
  hypotheses of `heavy_of_retained` (`sweepRetained`, `firstRetained`,
  `middleRetained`, `finalDate`) and **both** hypotheses of `sweep_of_words`
  (`contact`, `evalBound` in `src/Uniform2752LargeSweepWords.lean:24–31`) are
  **jointly satisfiable (true with positive tick slack)** on the actual 2,752
  construction, and their Lean binders match what a producer can supply.
* **Two concrete binder defects in the lower `Donor` process/order layer on
  `ef576b2410` (both affecting the unbridged `Donor → sweep_of_words.contact`
  connection, and both straightforward to fix before wiring `contact`):**
  1. **Blocking `R`-revisit zeroing bug in `Donor.lagProcess` + state-independent
     `basic` in `Donor.lagVisit` (`src/Uniform2752LargeSweepProcess.lean:52–54,
     102, 114–121`):** `lagProcess` passes `sourceLeg A d y` (`if x ∈ A then
     d x y else ⟨0,0,0,0⟩`) into `lagVisit`, whose `cost s l` evaluates
     `(sourceLeg A d y x).mass`. Because `p : Fin n ≃ ↥(A ∪ R)` records visits to
     `R` in `s : History L X` and `Disjoint A R` forces `x ∉ A` for every
     `x ∈ R`, **`lagProcess` assigns `cost s l = 0` to every transition of any
     helper label `l` after `l` visits any element of `R`** (such as an ordinary
     arrival in blocks `1..9` or a complete-root contact in slots `36..42`). On
     the actual ticket draw, trajectories where a label arrives, exits, and later
     hits another marker in `A ∪ R` have strictly positive probability, making
     `event_price`'s `estimate` premise (`∑_{y ∈ I : A ∪ R ⊆ T y} w y ≤ q.total`)
     **unsatisfiable via `lagProcess`** whenever `R` contains any non-terminal
     contact. Moreover, even after restricting `sourceLeg` to `extra`,
     `lagVisit`'s state-independent `basic _ l := budget l` cannot pay the
     lag-`10` (or guard lag-`9..10`) excess of an **arrival-exit** `x₀ ∈ R`
     within `(L_s + e)/2048` (`(L_44 + 3e)/2048`), because `visits_priced`
     quantifies over all `l : Fin q` and all `History` states `s`; letting
     `basic s l` read `s.val l` (which `Visit` and `Records` already permit)
     fixes both issues cleanly (see §3.1).
  2. **Guard-destination binder mismatch in `Donor.frame_order`
     (`src/Uniform2752LargeSweepFrame.lean:78–83`):** `frame_order` requires
     `near : ∀ x y : X, (d x y).live → (d x y).start ≤ slot x + 9 →
     (d x y).sameFrame` across **all** `x, y : X`. When `X` contains both root
     `35` (`slot x = 35` by `covered_of_order`'s `owner`) and a turn-`44`
     noncenter guard witness `y ∈ R` (`(d x y).start = 44 = slot x + 9`), `D_35`
     at lag `9`, `O_36` at lag `8`, and `X(35, 0..6, ·)` at lags `7..1` have
     reachable short-lag transitions to guard offsets `{±512, ±513, ±1024}` with
     `(d x y).delta ≠ 0`, refuting `(d x y).sameFrame` (since `Leg.miss` proves
     `sameFrame → delta = 0`). The underlying `covered_of_order` premise
     `direction : ∀ x y, (d x y).reachable → slot x < slot y` **is** satisfiable
     (giving guard/complete contacts `slot y ≥ 36`), so `frame_order` simply
     needs `near` restricted to ordinary destinations (or `slot y ≤ 35`; see
     §3.2).

### Master table of open hypotheses and unbridged interfaces

| Layer & declaration | Open hypothesis / interface | Satisfiable on actual 2,752 draw? | Lean binder fit? | Circularity? | Producer status |
|---|---|---|---|---|---|
| **I.1** `LargePort.heavy_of_retained` (`Uniform2752LargeRetained.lean:18`) | `sweepRetained` (`78` rows, `46 ≤ i+1 < edgeCut k`) | **YES** (min row margin `≥ 0.020396` tick in `DeepSweep.md` §6) | **YES** — exact match to `sweep_of_words` conclusion at `q = i+1` | **NONE** (`Marked*` proves `sweepCharge` unconditionally) | **PARTIAL** (`sweep_of_words` on `ef576b2410` reduces it to `contact` + `evalBound`; **no closed producer yet**) |
| **I.2** `LargePort.heavy_of_retained` (`Uniform2752LargeRetained.lean:22`) | `firstRetained` (`51` rows, `29 ≤ i+1 ≤ 45`, dates `0..25` on `allowed`) | **YES** (min row margin `≥ 0.008107` tick; `(32,29)` split saving `1,518,252` ticks verified) | **YES** — `spillS` sits inside `W k (i+1) * (… + spillS)` matching `firstPrice` | **NONE** (`MarkedEarly` proves `¬allowed` spill `≤ spillS`) | **NO PRODUCER YET** (zero Lean reduction modules beyond `capped_early`) |
| **I.3** `LargePort.heavy_of_retained` (`Uniform2752LargeRetained.lean:26`) | `middleRetained` (`51` rows, `29 ≤ i+1 ≤ 45`, dates `26..35` on `allowed`) | **YES** (min row margin `≥ 0.009930` tick; `(32,29)` split saving `29,459` ticks verified) | **YES** — pure retained sum on `allowed`, with `middleSpill ≤ 21,242` already discharged | **NONE** (`MarkedPhysical` proves joint 13-center + resolution rate `1/(2048·512)`) | **NO PRODUCER YET** (zero Lean reduction modules beyond `capped_middle`) |
| **I.4** `LargePort.heavy_of_retained` (`Uniform2752LargeRetained.lean:30`) | `finalDate` (`408` `(k,i,j)` triples, `29 ≤ i+1 ≤ 45`, `36 ≤ j ≤ 43`) | **YES** (`114,961,731 + 205 = 114,961,936` ticks, `816` exact zeros at `j = 41..43`) | **YES** — unrestricted per-triple `W * prob (deepAt j) ≤ dateCap`, matching `DeepFinal.md` | **NONE** | **NO PRODUCER YET** (`main` has `Physical.partition`, `Cohort40/44`, and marginal `prefix_fold_row`, **not** joint `(c, π)` census or finish) |
| **II.1** `SweepMatrix.sweep_of_words` (`Uniform2752LargeSweepWords.lean:24`) | `contact` on shared `(w, g)` (`9` brackets `e ∈ {1,2,3,4,5,8,13,20,29}`, fixed `History` `h`, fixed `ArrivalProfile` `y`) | **YES** (holds with equality on `startMass` and valid upper tariff on `(w, g)`) | **YES** — conditioning is fixed via unconditional joint conjunction `… ∧ encode = h ∧ arrivalCode = y` | **NONE** (`rank_eq` expands signed masks only *after* nonnegative upper rates are fixed) | **NO PRODUCER YET** (`Donor` library is not yet connected to `Event.regular`, `Words`, or `g`) |
| **II.2** `SweepMatrix.sweep_of_words` (`Uniform2752LargeSweepWords.lean:30`) | `evalBound` on shared `(w, g)` (`∑_e directedCost ≤ 1001/1000 * ninePrice k q`) | **YES** (exact 9-bracket directed evaluation equals `ninePrice k q`, leaving `0.1%` slack; `ninePrice/sweepBound ∈ [0.8714, 0.9985]`) | **YES** — `nine_room` (`Uniform2752LargeSweepNine.lean:110`) closes `1001/1000 * ninePrice ≤ sweepBound` by `decide +kernel` | **NONE** (both `directed true` and `directed false` contract the same nonnegative `wordSchedule k w g`) | **NO PRODUCER YET** (requires concrete `(w, g)` tables and kernel evaluation) |
| **III.1** `Donor.event_price` + `Donor.lagProcess` (`Uniform2752LargeSweepEvent.lean:23`, `Process.lean:114`) | `estimate` supplying `RecordProcess S L X E b e R A` via `lagProcess` / `lagVisit` | **UNSATISFIABLE VIA `lagProcess` AS WRITTEN** whenever `R` has arrivals or complete slots `36..42` (**satisfiable** for `RecordProcess` itself once `lagProcess`/`lagVisit` are patched) | **NO (`lagProcess` / `lagVisit` BUG)** — `sourceLeg` zeros `.mass` after any `x ∈ R`, and `lagVisit.basic` ignores `s : History L X` for arrival-exits (see §3.1) | **NONE** (`witnessed_labels` uses independence across distinct labels only, never across slots) | **NO PRODUCER YET** (patch `lagProcess`/`lagVisit`, then connect `witnessed_labels` + `first_witness` + initial-center exit legs) |
| **III.2** `Donor.covered_of_order` + `Donor.frame_order` (`Whole.lean:134`, `Frame.lean:78`) | `direction : ∀ x y, E x y → slot x < slot y` via `frame_order`'s `near` | `covered_of_order` **YES**; `frame_order` **NO** if `X` includes root `35` and turn-`44` guard witnesses | **PARTIAL MISMATCH** — `frame_order.near` fails on `(x ∈ root 35, y = guard_44)` where `start = 44 = slot x + 9` has `(d x y).delta ≠ 0` (see §3.2) | **NONE** | **PARTIAL** (`frame_order` proved for ordinary band `[1024,1536]`; needs guard case split + target-indexed `X`) |
| **III.3** `Donor.active_acquire` + `Markers.cover` (`Active.lean:11`, `Cover.lean:45`) | `Markers X` (`five`, `full`, `dis`), `event` (`c_t` length cover), `ratio`, `scale`, `rounded`, `price` | **YES** (padding `s.small := univ \ s.big` with `weight = 0` preserves `V` on real sites and zeros `V` on dummy sites; `c_t > 0` for `q = 46..73`) | **YES** — `v.coeff U ≤ s.coeff c d U` cleanly accommodates omitted prefix sites and omitted `t = 35` endpoints | **NONE** (`Φ_r` is a formal multilinear functional, not a physical independence claim) | **PARTIAL** (`price_rows`, `weighted_pair`, `exit_sum` proved on `ef576b2410`; **no producer yet** for `Cyclic.good` at `q = 46..73`, `c_t` cover, `R_k`/`A_t(w)` tables, or slots `36..43`) |
| **III.4** `Donor.TapeCap` (`Tape.lean:15`) vs `Alias29ContactsDraw.draw` | Horizon `D` for date-`45` complete-root markers (`t = 36..43`) vs turn-`44` `Column` average `g e` | **YES** (0 date-`44` overlaps with `{0, ±512, ±513, ±1024}` and 0 date-`45` marker parents in `{0, ±512, ±513, ±1024, O_44, Exit_44}`) | **CARE REQUIRED** — `Core k` has `44` bits (`site 0..44`), while `site 45` reads `Event.turn x 44` (bit 0 of `Column`); guard-tested labels must stop `TapeCap` at `u ≤ 44` with `D = 45` (see §3.4) | **NONE** | **NO PRODUCER YET** (no Lean module yet prices complete roots `36..43` or terminal guard `D(h,b)`) |

---

## 1. Layer I audit: `heavy_of_retained`, `LargeDirect`, and `Uniform2752Marked*`

### 1.1 Endpoint check and non-circularity of H0 + H + spill discharge

1. **Exact match to `hH1`:** `LargePort.heavy_of_retained`
   (`src/Uniform2752LargeRetained.lean:18–33`) proves
   `10^6 * largeBill coreHeavy ≤ 71358/100` in namespace
   `Short2755.Primary.RootGame.Alias29.Reentry.LargePort`. Via `LargePort.heavy`
   (`src/Uniform2752LargePort.lean:99`), this invokes
   `HeavyBillParts.hH1_of_inputs` (`src/Uniform2752HeavyBillParts.lean:77`),
   which combines `HeavyBillParts.both_le` (`Caps.Duo.scheduled109`,
   `10^6 * largeBill (during bothRate) ≤ 109 * 4002 / 4379 ≈ 99.616`) with
   `large_note` (`520,025,277 / 2^20 ≈ 495.935`) to close `hH1` with
   `118.03 μG` of budget slack (`595.551 ≤ 713.58`).
2. **Non-circular instantiation of `LargePort.Prices`:**
   In `LargePort.direct` (`src/Uniform2752LargeDirect.lean:18–27`), `keepAll` is
   set to `True` with four empty exceptional sets (`B₁ = B₂ = B₃ = B₄ = ∅`),
   discharging the outer `303,597`-tick allowance of `hH1_of_inputs` trivially
   while keeping the true `prob q` quantities inside `Pointwise`:
   * `regular k q := prob q (fun a r => Event.regular k a r)`,
   * `early k q := ∑ j ∈ range 26, prob q (deepAt j k q)`,
   * `middle k q := ∑ j ∈ Ico 26 36, prob q (deepAt j k q)`,
   * `spill := 0`,
   * `lastTicks k q j b := if b.val = 0 then W k q * prob q (deepAt j k q) else 0`.
   Then `heavy_of_retained` splits each unrestricted probability into its
   retained part (`sweepAllowed` for `q ≥ 46`; `allowed` for `29 ≤ q ≤ 45`,
   `j < 36`) plus its exceptional complement using proved physical count bounds:
   * **Sweep spill (`Uniform2752MarkedSweep.lean:45–52`):**
     `sweep_unrestricted` bounds `prob q (E ∧ ¬sweepAllowed)` by
     `sweepCharge k q = C(q,30)/u^30 + C(q,16)/(16u)^16 + 10·C(q,13)/2048^13 + 11·C(q,15)/1024^15`.
   * **Early spill (`Uniform2752MarkedEarly.lean:24–31`):** `deep_band_split`
     (`Uniform2752MarkedBand.lean:47`, using `firstUnique` so `deepAt j` events
     are pairwise disjoint across `j`) and `plain_spill` bound
     `prob q (¬allowed ∧ ∃ j < 26, deepAt j)` by a **single** unmarked
     `spillS (Event.width k) q = C(q,34)/u^34 + C(q,19)/(16u)^19 + 10·C(q,13)/2048^13 + 11·C(q,15)/1024^15`.
   * **Middle marked spill (`Uniform2752MarkedMiddle.lean:64–70`,
     `Uniform2752MarkedPhysical.lean:28–33`, `Uniform2752LargePortSpill.lean:24`):**
     `unrestricted` bounds `prob q (¬allowed ∧ ∃ j ∈ [26,36), deepAt j)` by
     `middleSpill k q`, replacing the 13-center term by `(q/512) · 10 · C(q,13) / 2048^13`
     via `necessary_resolution` (`Uniform2752MarkedResolve.lean:82`: at boundaries
     `8, 12` use `resolves` at turn `24` with lag `≥ 12`; at boundaries `16..44`
     use exact site agreement at turn `5 - k.val ∈ {3,4,5}` where sites lie `< 512`
     and gap is `≥ 11`) and `overlap_rate` (`Uniform2752MarkedJoint.lean:40`,
     proving `(boundary ∩ resolution).card * (2048 * 512) ≤ Fintype.card Ticket`
     without assuming independence of the two events when a single label supplies
     both!). `spillTotal` proves by `decide +kernel` that the weighted sum across
     all `51` pairs is `≤ 21,242` ticks (`20,730.94` exact).
   * **Integer budgets (`Uniform2752LargeOriginalCaps.lean`,
     `Uniform2752LargePortExit.lean`, `Uniform2752LargePortTotals.lean`,
     `Uniform2752LargeDateCaps.lean`):** `decide +kernel` verifies
     `firstOriginal_sum = 390,492,639`, `middleOriginal_sum = 9,286,386`, the
     `(k = 1, q = 29)` bracket-`4` split savings `1,518,252` and `29,459`
     (`388,974,387 + 9,256,927 + 21,242 ≤ 390,189,042 + 9,286,386` with `311,832`
     ticks of room), `sweepTotals = (1,199,707, 4,037,459, 47,150)` (sum
     `5,284,316`), and `perDate` / `dateTotal = 114,961,936`.

### 1.2 Audit of the four open hypotheses of `heavy_of_retained`

All four hypotheses quantify over `k : Fin 3` and `i ∈ range 98` with `live k i`
(`28 < i + 1 ∧ i + 1 < edgeCut k`, where `edgeCut = [69, 73, 74]`):

1. **`sweepRetained` (`78` pairs: `q = i + 1 ∈ [46, 68], [46, 72], [46, 73]`):**
   ```lean
   W k (i+1) * (MiddleBand.sweepCharge k (i+1) +
     prob (i+1) (fun a r => Event.regular k a r ∧
       MiddleBand.sweepAllowed (MiddleBand.physical k (i+1)) a r)) ≤ sweepTicks k (i+1)
   ```
   * **Satisfiability & binder fit:** **True** on the uniform ticket law; exact
     syntactic match (with `q := i + 1`) to the conclusion of
     `SweepMatrix.sweep_of_words` (`src/Uniform2752LargeSweepWords.lean:32–34`).
     Across all `78` pairs, `DeepSweep.md` §6 and
     `Uniform2754WorkerThreeRetainedH12752.md` §3 verify `t - 1 < W · R ≤ W · R⁺ < t`
     with minimum distance `≥ 0.020396` tick to `sweepTicks k q`.
2. **`firstRetained` (`51` pairs: `q = i + 1 ∈ [29, 45]` at each `k ∈ {0,1,2}`):**
   ```lean
   W k (i+1) * ((∑ j ∈ range 26, prob (i+1) (fun a r =>
     deepAt j k (i+1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i+1)) a r)) +
       spillS (Event.width k) (i+1)) ≤ firstPrice k (i+1)
   ```
   * **Satisfiability & binder fit:** **True.** Note that `MiddleBand.physical`
     defines `edge r b` via `block_arrivals k r b` (`Uniform2752MarkedBlock.lean:13`),
     which counts **all** helper arrivals `(a l).site t ≠ r.site t ∧ (a l).site (t+1) = r.site (t+1)`
     in block `b`, **including** any compulsory arrival — matching
     `DeepFirstInterval.md` §1 ("at most 14 arrivals over the four turns in each
     of the eleven blocks, including every compulsory arrival"). At `(k, q) ≠ (1, 29)`,
     `firstPrice k q = firstOriginal k q`, where `DeepFirstInterval.md` §6 verifies
     minimum margin `≥ 0.008107` tick across all `51` rows using the 8-bracket
     endpoints `MiddleBand.endpoints false false = {1,2,3,5,8,13,20,33}`; at
     `(k, q) = (1, 29)`, `firstPrice 1 29 = 48,351,916 - 1,518,252 = 46,833,664`,
     and `Uniform2754WorkerThreeRetainedH12752.md` §2 verifies that the 9-bracket
     partition `MiddleBand.endpoints false true = {1,2,3,4,5,8,13,20,33}`
     (`MiddleBand.capped_early k true` in `Uniform2752MarkedCaps.lean:13`) gives
     `46,833,663.658 ≤ 46,833,664` (`0.342` tick slack).
3. **`middleRetained` (`51` pairs: `q = i + 1 ∈ [29, 45]` at each `k ∈ {0,1,2}`):**
   ```lean
   W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
     deepAt j k (i+1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i+1)) a r))
       ≤ midPrice k (i+1)
   ```
   * **Satisfiability & binder fit:** **True.** Unlike `firstRetained`, there is
     no `+ spillS` term on the left-hand side because `heavy_of_retained` has
     already split off and paid `middleSpill` via `MarkedMiddle.unrestricted`.
     At `(k, q) ≠ (1, 29)`, `midPrice k q = middleOriginal k q` (minimum margin
     `≥ 0.009930` tick in `DeepMiddle.md` §4); at `(k, q) = (1, 29)`,
     `midPrice 1 29 = 1,397,158 - 29,459 = 1,367,699`, and the 9-bracket
     partition (`MiddleBand.capped_middle 1 true` in
     `Uniform2752MarkedPartition.lean:45`) gives `1,367,698.712 ≤ 1,367,699`
     (`0.288` tick slack).
4. **`finalDate` (`408` triples: `q = i + 1 ∈ [29, 45]`, `j ∈ Ico 36 44`):**
   ```lean
   W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j
   ```
   * **Satisfiability & binder fit:** **True.** Note that `heavy_of_retained`
     strengthens `LargePort.RowInputs.dates` (which only required the width/load
     sum per date `below (last p · · j) ≤ dateTicks j`) to the per-triple bound
     `≤ dateCap k (i+1) j` (`Uniform2752LargeDateCaps.lean:45`). That stronger
     per-triple binder is still satisfied on every one of the `408` triples,
     because `dateCap k q j` is defined in `Uniform2752LargeDateCaps.lean:17–41`
     as the sum of the nine per-label integer ceilings of `DeepFinal.md` §4–5
     for that specific `(k, q, j)` triple (`8` Guard degree groups + `1` separate
     label-11 ceiling at `j < 40`; `9` Guard groups `min(d, 11)` at `j ≥ 40`).

---

## 2. Layer II audit: Sweep matrix and word reduction (`sweep_of_words`)

On `ef576b2410`, the `78`-row `sweepRetained` obligation is reduced through:
* `sweep_of_schedule` (`src/Uniform2752LargeSweepSchedule.lean:38`),
* `sweep_of_products` (`src/Uniform2752LargeSweepAssembly.lean:15`), and
* `sweep_of_words` (`src/Uniform2752LargeSweepWords.lean:22`),

which asks, for each fixed `(k, q)` with `46 ≤ q < edgeCut k`, for a sample type
`X_word : Type`, block word tables `w : ℕ → Fin 11 → Words X_word`, and terminal
guard vectors `g : ℕ → Fin 30 → ℚ` (indexed by bracket endpoint `e : ℕ`)
satisfying two hypotheses:

1. **`contact` (`Uniform2752LargeSweepWords.lean:24–29`):**
   ```lean
   ∀ e ∈ MiddleBand.endpoints true true, ∀ h : History,
     accepts (preceding e) e (decide (e = 1)) h.2 → ∀ y, validProfile k h y →
     prob q (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true true e a r) ∧
       encode k a r = h) ∧ arrivalCode k a r = y) ≤
       startMass k q h.1 * (g e (h.2 10).1 *
         ∏ b, (w e b).entry (previousCount h b) (h.2 b).1 (y b))
   ```
2. **`evalBound` (`Uniform2752LargeSweepWords.lean:30–31`):**
   ```lean
   (∑ e ∈ MiddleBand.endpoints true true, (wordSchedule k w g).directedCost k q e)
     ≤ 1001 / 1000 * ninePrice k q
   ```

### 2.1 Audit of `contact` and `evalBound`

* **Joint satisfiability:** **Yes.** Instantiating `(w e b, g e)` at each of the
  nine endpoints `e ∈ MiddleBand.endpoints true true = {1,2,3,4,5,8,13,20,29}`
  with the 9-bracket Sweep §5 construction (`2^-112`-rounded slot charges
  `H_{4b+i}` as `(w e b).rate i`, block maximum arrival numerator `Pmax_{e,b}`
  inside `(w e b).mass`, and terminal guard vector
  `g e c = min(1, ∑_{j=0}^4 D(c, j) (P_{G,e}/2048)^j / (1020^(1+c+j) j!))`):
  * On `(e, h, y)` satisfying `accepts` and `validProfile k h y`, `startMass k q h.1`
    equals the exact probability `C(q, c_0) (u - 1)^(q - c_0) / u^q` that
    precisely `c_0 = h.1.val` helpers start on `Event.owner k r`.
  * By `central_run` (`Uniform2752MarkedRun.lean:15`), a helper label has at most
    one center run in each 4-turn block `b`, so the `c_b + m_b` runs in block `b`
    read distinct helper tickets' block-`b` words, which are independent across
    labels and across blocks `0..10` and independent of `Core k` and `Column`
    under `Alias29ContactsDraw.draw` (`src/Alias29ContactsDraw.lean:45`).
  * `(wordSchedule k w g).directedCost k q e` (`Uniform2752LargeSweepSchedule.lean:34`,
    contracting on the `2^-176` grid via `grid true` and `grid false` in
    `Uniform2752LargeSweepMatrix.lean:58–89`) evaluates on the nose to
    `ninePrice k q` (`src/Uniform2752LargeSweepNine.lean:99`), leaving the full
    `1/1000 * ninePrice k q` factor in `evalBound` as spare headroom. Across all
    `78` live rows, `ninePrice k q / sweepBound k q ∈ [0.871442, 0.998510]`, and
    `nine_room` (`Uniform2752LargeSweepNine.lean:110`) already proves
    `1001 / 1000 * ninePrice k q ≤ sweepBound k q` by `decide +kernel`.
* **Binder check on `Words` (`Uniform2752LargeSweepEntries.lean:27–33`):**
  `Words` requires `hm : ∀ x, 0 ≤ mass x` and `hr : ∀ i, 0 ≤ rate i`, and defines
  `w.entry c h m := rankCost (w.samples c h m) w.mass w.miss w.rate`. By
  `rank_eq` (`Uniform2752LargeSweepRank.lean:24`),
  ```lean
  rankCost samples mass miss rate = ∑ x ∈ samples, mass x * ∏ i ∈ miss x, rate i
  ```
  Notice two clean consequences for a producer:
  1. `rate i` is the **full** slot charge `H_{4b+i} ≥ 1` (not `H_{4b+i} - 1`;
     `coefficient rate S = ∏_{i ∈ S} (rate i - 1)` subtracts `1` internally).
  2. A producer does **not** even have to prove inclusion-exclusion nonnegativity
     of inverted exact-mask counts in order to inhabit `Words`: taking `samples c h m`
     to be the physical block-word configurations (or exact unresolved masks
     `J ⊆ Fin 4` after proving inclusion-exclusion on exact word counts) makes
     `hm` immediate, while `rankCost` still exposes the 16-mask sum
     `∑_{S ⊆ Fin 4} (∏_{i ∈ S} (rate i - 1)) · (∑_{x : S ⊆ miss x} mass x)` for
     fast polynomial evaluation.
* **Non-circularity of signed bracket and mask subtractions:**
  Both subtractions in `SweepMatrix` avoid inserting upper estimates into negative
  terms: `Words` fixes the upper arrival numerator `Pmax_{e,b}` and rounded slot
  rates `H_t` **before** `rankCost` expands `(H_t - 1)`, and `walk_eq` /
  `crossed_eq` (`Uniform2752LargeSweepMatrix.lean:45`,
  `Uniform2752LargeSweepWalk.lean:29`) subtract `value false` from `value true`
  on the **identical** nonnegative `Layer` matrices `splitBlock (preceding e) e ((w e b).block k b)`,
  with `directed false` rounded **down** (`grid_lower`) and `directed true`
  rounded **up** (`grid_upper`).

---

## 3. Layer III audit: `Donor` process, order, marker, and tape binders

The `Donor` namespace (`Uniform2752LargeSweepDonor.lean` through
`Uniform2752LargeSweepRows.lean`) builds the algebraic and geometric machinery for
Sweep §4 Lemma 1 (`event_price`, `records_price`, `covered_of_order`,
`frame_order`, `lagProcess`, `witnessed_labels`, `TapeCap`, `first_witness`,
`active_acquire`, `Markers.cover`, `weighted_pair`, `exit_sum`, `price_rows`),
but is **not yet connected** to `Event.regular` or `sweep_of_words`. Auditing its
binders against what the `contact` producer must supply uncovers **two genuine
binder mismatches** (§3.1 and §3.2) and **two subtle representation constraints**
(§3.3 and §3.4).

### 3.1 Blocking binder defect in `Donor.lagProcess` and `Donor.lagVisit` (`src/Uniform2752LargeSweepProcess.lean`)

In `Donor.event_price` (`src/Uniform2752LargeSweepEvent.lean:13–26`):
* `all : List (Root X)` is the list of candidate early roots (`t ∈ 0..35`), and
  `us` (`us.Sublist all`) is the sublist of early roots left unresolved by the
  center runs.
* `A : Finset X` (`realizable (T y) us.reverse A`) is a realized union of early
  root monomials (`D, O, X` markers from unresolved slots `t ≤ 35`).
* `R : Finset X` (`Disjoint A R` by `outside`) is the set of **all other
  prescribed contacts** whose date/guard prices appear in the conclusion's
  `∏ x ∈ R, P x` — namely:
  1. the `∑_b m_b` ordinary arrival contacts `A_s` in blocks `1..10`,
  2. the chosen complete-root monomial markers at unresolved slots `t ∈ 36..43`, and
  3. the `b ≤ 4` chosen noncenter guard witnesses at turn `44`.
* `estimate` (`Uniform2752LargeSweepEvent.lean:23–25`) requires, for each
  realized `A` with `Disjoint A R`:
  ```lean
  ∃ q : RecordProcess S L X E b e R A,
    (∑ y ∈ I, if A ∪ R ⊆ T y then w y else 0) ≤ q.total
  ```

Now inspect `Donor.lagProcess` and `Donor.lagVisit`
(`src/Uniform2752LargeSweepProcess.lean:48–66, 102, 114–136`):
```lean
def lagVisit (y : X) (d : X → Leg) (fresh budget : L → ℚ) ... : Visit L X where
  site := y
  cost s l := (s.val l).elim (fresh l) (fun x => (d x).mass)
  basic _ l := budget l
  base := ∑ l, budget l
  extra x := (d x).delta
...
def sourceLeg (A : Finset X) (d : X → X → Leg) (y x : X) : Leg :=
  if x ∈ A then d x y else ⟨0,0,0,0⟩

def lagProcess (p : Fin n ≃ ↥(A ∪ R)) (d : X → X → Leg)
    (fresh budget : X → L → ℚ) ... :
    RecordProcess (History L X) L X (fun x y => (d x y).reachable)
      (fun y => ∑ l, budget y l) (fun x y => (d x y).delta) R A :=
  processOfVisits (fun i =>
    let y := (p i).val
    lagVisit y (sourceLeg A d y) (fresh y) (budget y) ...) ...
```

**Defect 1A (`sourceLeg` zeros `.mass` after every visit to `R`):**
* `p : Fin n ≃ ↥(A ∪ R)` orders all contacts in `A ∪ R`. When step `i` has
  `x₀ := (p i).val ∈ R` and assigns `x₀` to helper label `l`, `Visit.record`
  updates `s` to `s.update l x₀`, so `s.val l = some x₀`.
* Suppose that **same** helper label `l` subsequently witnesses any later contact
  `y := (p j).val ∈ A ∪ R` (`j > i`). Because `x₀ ∈ R` and `Disjoint A R`, we
  have `x₀ ∉ A`, so `sourceLeg A d y x₀ = ⟨0, 0, 0, 0⟩`. Since
  `⟨0, 0, 0, 0⟩.live` (`0 < 0`) is false, `(sourceLeg A d y x₀).mass = 0`, so
  **`lagProcess` evaluates `(v j).cost s l = 0` and `pathPrice v History.blank f = 0`!**
* **Explicit physical counterexample:** Take any live `(k, q)` (e.g. `k = 0, q = 46`),
  any history with at least one arrival in block `1` (`x₀ = A_4 ∈ R` arriving at
  turn `4` and departing at turn `5`, finishing at `Sibling w 5` on date `6`) and
  any later contact `y ∈ A ∪ R` at date `s ≥ 17` (lag `s - 6 ≥ 11`, e.g. a later
  arrival in block `5`, a `D/O/X` marker in `A`, a complete-root marker in
  `36..43`, or a guard witness at `44`). On the actual uniform ticket draw, a
  single helper ticket `l` satisfies both prescriptions (and all intermediate
  non-resolution conditions) with strictly positive probability (`≈ 1/2048` for
  the second hit), whereas every label assignment `f` giving both `x₀` and `y` to
  `l` receives `labelPrice = 0` in `lagProcess`. (And if `f` assigns a *different*
  label `l' ≠ l` to `y`, `l'` need not hit `y` at all on the draw where only `l`
  hits `y`.) Thus `witnessed_labels`'s `cost` premise and `event_price`'s
  `estimate` premise **fail** for `q := lagProcess …` whenever `R` contains any
  contact that can precede another contact on the same helper ticket (any arrival
  in blocks `1..9`, or any complete-root contact in slots `36..42`).

**Defect 1B (`lagVisit.basic` is state-independent, blocking lag-`10` / guard lag-`9..10` arrival-exits from `R`):**
* Why did `lagProcess` wrap `d` in `sourceLeg A`? Because `RecordProcess.eligible`
  (`src/Uniform2752LargeSweepJoined.lean:24`) requires `(v i).extra x ≠ 0 → x ∈ A`:
  members of `R` are terminal in the matching graph and **cannot** supply
  matching edges (`extra x = 0` for `x ∈ R`).
* For a Complete-root marker `x₀ ∈ R` (slots `36..43`, dates `≥ 36`), no later
  ordinary destination (`≤ 45`, lag `≤ 9`, `Leg.miss`) or guard destination at
  `44` (lag `≤ 8`, `guard_D/O/X`) is reachable at short lag anyway, so
  `(d x₀ y).delta = 0` and `(d x₀ y).mass ≤ 1/2048 ≤ budget y l` as soon as
  `cost` uses `(d x₀ y).mass` instead of `(sourceLeg A d y x₀).mass`.
* For an **arrival** `x₀ ∈ R` in blocks `1..8` whose center run exits at turn
  `t_exit` (`x₀.finish = t_exit + 1` at `Sibling w t_exit`), however, `x₀` **can**
  reach a later contact `y ∈ A ∪ R` at ordinary lag `10` (`s_y = t_exit + 11`,
  where `(d x₀ y).mass = 2/2048 = 1/2048 + 1/2048`) or a guard contact `y ∈ R` at
  `s_y = 44` at lags `9, 10` (`t_exit ∈ {33, 34}`, where `(d x₀ y).mass` is
  `4/2048` or `2/2048`). Because `x₀ ∈ R` must have `extra x₀ = 0`, `Visit.bound`
  (`cost s l ≤ basic s l + (s.val l).elim 0 extra` in
  `src/Uniform2752LargeSweepHistory.lean:69`, checked across **all** `s` and
  **all** `l : Fin q` by `visits_priced`) requires `(d x₀ y).mass ≤ basic s l`
  whenever `s.val l = some x₀`.
* Unlike initial-center exits (whose labels `l ∈ C_0` are fixed before
  `RecordProcess` runs and can therefore carry elevated `budget y l`), an arrival
  contact `x₀ ∈ R` can be assigned to **any** label `l : Fin q` in `History L X`.
  With `lagVisit`'s state-independent `basic _ l := budget l`, satisfying
  `2/2048 ≤ budget y l` for every `l` that can hold `some x₀` would force
  `budget y l ≥ 2/2048` (or `4/2048` at the guard) across all `q - c_0`
  off-center labels, blowing `base = ∑_l budget y l` far past `(L_s + e)/2048`
  and `(L_44 + 3e)/2048`.
* **Clean fix (no change needed to `Visit`, `Records`, `RecordProcess`, or
  `event_price`):** Both `Visit` (`Uniform2752LargeSweepHistory.lean:62`) and
  `Records` (`Uniform2752LargeSweepRecords.lean:14`) **already type `basic` as
  `History L X → L → ℚ`**. In `lagVisit` / `lagProcess`:
  1. Use `(d x y).mass` (unmasked by `sourceLeg A`) in `cost s l`, while keeping
     `extra x := if x ∈ A then (d x y).delta else 0`.
  2. Define `basic s l := budget y l + match s.val l with | some x => if x ∈ R then (d x y).delta else 0 | none => 0`.
     By `s.property : distinct s.val`, each `x ∈ R` appears in `s.val l` for **at
     most one** label `l`, so `∑_l basic s l ≤ (∑_l budget y l) + ∑_{x ∈ R} (d x y).delta`.
     Combined with `exit_extra` (`Uniform2752LargeSweepExit.lean:51`) and
     `exit_sum` (`Uniform2752LargeSweepIncoming.lean:89`), the sum of initial-center
     exit excesses in `budget y` plus arrival-exit excesses in `R` is at most
     `(e + a)/2048` at ordinary dates and `3e/2048` at the guard, matching
     `P_s` and `P_G` in Sweep §4 exactly.

### 3.2 Guard-destination binder mismatch in `Donor.frame_order` (`src/Uniform2752LargeSweepFrame.lean:78–83`)

To discharge `covered E (T y) us.reverse` in `event_price`, `covered_of_order`
(`src/Uniform2752LargeSweepWhole.lean:134–140`) asks for `slot : X → ℕ` and
`idx : Root X → ℕ` such that:
```lean
(order : vs.Pairwise (fun v w => idx w < idx v))
(owner : ∀ v ∈ vs, ∀ x, owns v x → slot x = idx v)
(direction : ∀ x y, E x y → slot x < slot y)
```
Note that `direction` quantifies over **all** `x, y : X` (not just `x, y` owned
by roots in `vs`), and `lagProcess` fixes `E x y := (d x y).reachable`.

In `src/Uniform2752LargeSweepFrame.lean:78–83`, `frame_order` proposes to prove
`∀ x y, (d x y).reachable → slot x < slot y` from:
```lean
(latest : ∀ x y, (d x y).start ≤ slot y + 9)
(near   : ∀ x y, (d x y).live → (d x y).start ≤ slot x + 9 → (d x y).sameFrame)
```
* **Why `near` fails when `X` includes root `35` and turn-`44` guard witnesses:**
  By `owner`, every marker `x` of root `35` (including `D_35` at `finish = 35`,
  `O_36` at `finish = 36`, and `X(35, 0..6, ·)` at `finish = 37..43`) must share
  `slot x = idx v_35 = 35`. Let `y ∈ R` be a noncenter guard witness at date `44`
  (`(d x y).start = 44`), e.g. at offset `+512` or `+513` from `w_44`. Then
  `(d D_35 y).live` (`35 < 44`) and `(d D_35 y).start ≤ slot D_35 + 9` (`44 ≤ 44`)
  both hold. On e.g. `w_35 = … = w_44 = 0`, `D_35 = 1025` has lag-`9` image
  `(1025 · 512 + [0, 512)) mod 2049 = [256, 768)`, which contains both `512` and
  `513`; thus `(d D_35 y).reachable` holds and `(d D_35 y).delta = 3/2048 ≠ 0`
  (indeed, Sweep §4 explicitly prices lag-`9` edges from root `35` into `P_G` via
  `3 A*_35`, `7 A*_35`, and `J_9`). Since `Leg.miss` proves
  `sameFrame → delta = 0`, `(d D_35 y).sameFrame` is **false**, refuting `near`.
* **Why `covered_of_order.direction` itself is still satisfiable (and how to fix
  `frame_order`):** On a target-indexed contact type `X` (where `X` is the sum of
  early-root markers `(t : Fin 36, local_marker)` and `R`-contacts — note `X`
  must be slot-indexed rather than raw `Fin 46 × Fin 2049` so `owner` is well-defined
  and off-target site pairs do not create spurious edges), define:
  * `slot x := 2 * t + 1` (`idx v_t := 2 * t + 1 ∈ {1, 3, …, 71}`) for `x` in
    early root `t : Fin 36`,
  * `slot (A_s) := 2 * (s - 9)` for an ordinary arrival `A_s ∈ R` at date `s`
    (`0` if `s ≤ 9`), and
  * `slot y := 72 + date y` for complete-root contacts (`t ∈ 36..43`) and guard
    witnesses at `44`.
  Exhaustive checking modulo `2049` confirms `0` violations of
  `(d x y).reachable → slot x < slot y`: any early root `t_1` reaching `A_s` has
  `s - t_1 ≥ 10` (`2 t_1 + 1 ≤ 2s - 19 < 2(s - 9)`), any `A_s` reaching early
  root `t_2` has `t_2 + 9 ≥ s + 1` (`2(s - 9) < 2 t_2 + 1`), and any source
  reaching a complete-root or guard contact `y` has `slot x ≤ 71 < 72 + date y`
  (or `date x < date y` within `72 + date`). Adjusting `frame_order` so `near`
  only applies when `y` is an ordinary contact (and using `slot x < slot y`
  directly when `y` is a late/guard contact) eliminates the mismatch.

### 3.3 Verification of `Markers` / `active_acquire` / `outside` on a multi-slot universe `X`

1. **Padding `Markers.small` across `X` (`src/Uniform2752LargeSweepRates.lean:11–15`,
   `Active.lean:11–30`, `Cover.lean:45–52`):**
   `Markers X` requires `full : ∀ x, x ∉ big → x ∈ small`, and `active_acquire`
   requires `five : s.big.card = 5` and `dis : Disjoint s.big s.small`. At every
   slot `t ≤ 35`, the five formal weight-`128` markers `D_t` (date `t`),
   `O_{t+1}` (date `t+1`), `X(t,0,0)` and `X(t,0,1)` (date `t+2`, differing by `1`
   mod `2049`), and `X(t,1,1)` (date `t+3`) are always `5` distinct elements, so
   `five` holds even when some of those dates lie on the unsupported early prefix
   (`u · 2^s ≤ 1024`, handled by setting the physical `v.coeff {x} := 0 ≤ s.coeff c d {x}`
   in `active_acquire`, where `localMax` only inspects `U` with `v.coeff U ≠ 0`).
   Setting `s.small := univ \ s.big` and `s.weight x := 0` for all `x ∈ X` outside
   slot `t`'s `263` formal short markers makes `incr r 0 m k = 0`
   (`Uniform2752LargeSweepMoment.lean:11`), which leaves `s.V r d ∅` and
   `s.V r d J` on positive-weight subsets unchanged while giving `s.V r d J = 0`
   whenever `J` contains any zero-weight site. Thus `hv`, `rounded` (with
   `a x = 0`), `ratio`, and `Markers.cover` all hold without type friction.
2. **Simultaneous-contact disjointness (`outside : Disjoint A R` in
   `event_price`):** Exhaustive enumeration across all `2^10` ten-bit target
   suffixes modulo `2049` confirms **zero** same-date site collisions among
   `w_s` (center), `A_s` (arrival), `D_s`, `O_s`, `Sibling w (s-1)` (exit), and
   all `X(s - n, n - 2, x)` (`2 ≤ n ≤ 9`), and **zero** collisions at date `44`
   between retained `X` markers (after omitting the two age-`7` endpoints
   `x ∈ {0, 128}` of slot `35`, which otherwise hit `{±512, ±513, ±1024}` on `4`
   suffixes) and the guard set `{0, ±512, ±513, ±1024}`. Hence `Disjoint A R`
   holds both on slot-indexed `X` and on physical `(date, site)` pairs, ensuring
   strictly increasing `finish < start` (`Leg.live`) per helper label.

### 3.4 Tape horizon `D = 45` (`Donor.TapeCap`) vs `Alias29ContactsDraw.draw` (`Core k` vs `Column`)

* In `src/Alias29ContactsDraw.lean:15–31, 45`, `draw k : Ticket ≃ Core k × Vector11 × Column × Event.Other k`
  puts only the first **44** fair bits (`Bits 44`, controlling `.site 0` through
  `.site 44`) into `Core k`, while **turn 44 (`Event.turn x 44`, which determines
  `(Event.path k x).site 45`) is the first component of `Column`!**
* Meanwhile, complete-root markers at unresolved slots `t ∈ 36..43` include level
  `i = 43 - t` at **date `45`** (`(Event.path k (a l)).site 45`; at `t = 43`,
  the retained far endpoint `X(43, 0, 1 - b_43)` is at date `45`).
* In `Donor.TapeCap` (`src/Uniform2752LargeSweepTape.lean:15`), taking the
  per-label path carrier `Y` to include owner plus **45** turns (`D = 45`, using
  `Event.path k` rather than `routeOf k (draw k x).1`, since `routeOf` hardcodes
  `dir 44 = false`) handles date-`45` contacts cleanly, **provided** the producer
  factors the terminal `1020`-column guard average `g e (h.2 10).1` properly:
  exhaustive checking across all `2^11` eleven-bit suffixes modulo `2049`
  confirms **zero** retained date-`45` complete-root markers (`t = 36..42` full,
  `t = 43` far endpoint `1 - b_43`) whose two date-`44` parents intersect
  `{w_44 + g | g ∈ {0, ±512, ±513, ±1024}} ∪ {O_44, Sibling w 43}`. Consequently,
  no helper label witnessing a date-`45` marker can belong to the `(h.2 10).1`
  surviving centers or the `b ≤ 4` selected noncenter guard witnesses at `44`.
  For those guard-tested labels, `followsTape` stops at `u ≤ 44`, leaving all
  three coordinates of `Column` (`Event.turn x 44`, `Event.turn x 45`, and the
  block-`11` rank in `Fin 255`) unconditioned and uniform over the `1020` columns
  conditional on the target ticket `r`.

---

## 4. Producer inventory across `main` and worker branches

### 4.1 Already proved in Lean (no open physical assumptions)

* **On `main` (`0e72c7a86b`):**
  * Top H1 split and row combinators: `HeavyBillParts.both_le`, `hH1_of_rows`,
    `hH1_of_inputs` (`src/Uniform2752HeavyBillParts.lean`), `large_note` and
    `union_le_regular` (`src/Uniform2752LargeCut.lean`), `sweep_row`
    (`src/Uniform2752LargeSweep.lean`), `he_of_counts` / `notA_spill`
    (`src/Uniform2752SpillWire.lean`).
  * Ticket law and geometry primitives: `draw`, `drawSite`, `sameEnd`, `canonical`
    (`src/Alias29ContactsDraw.lean`), `emit` / `requiredSource` / `centerRun`
    (`src/Alias29ContactsEvents.lean`, `src/Alias29ContactsRun.lean`),
    `firstCone` (`src/Alias29ContactsDeepSplit.lean`), `injectiveMarks`
    (`src/Alias29ContactsMarkDistinct.lean`), `FrameOf.covers` and
    `completeCover` (`src/Alias29ContactsUncovered.lean`,
    `src/Alias29ContactsComplete.lean`), `Wave.valid{q}` (`src/Alias29WaveNumbers.lean`),
    `Wave.globalCap` / `localStep` (`src/Alias29WaveStats.lean`,
    `src/Alias29WaveLocal.lean`), and `Cyclic.witnessed` / `Cyclic.covered`
    (`src/Uniform2754HighSourceOrbitFirstScreen.lean`; note `main` has
    `Cyclic.good` kernel books only for `q = 4..28`, **not** `q = 29..73`).
  * Partial building blocks for `finalDate` (`36 ≤ j ≤ 43`):
    `Physical.partition` (`src/Uniform2754ChainRepairPhysicalClasses.lean`),
    `outerDraw` (`src/Uniform2754ChainOrderedProofFourth.lean`), `regionBound`
    (`src/Uniform2754ChainOrderedProofCarrier40.lean`), `closeOuter` and
    `guardAt` (`src/Uniform2754ChainOrderedProofLastFour.lean`), `Cohort40` /
    `Cohort44` (`src/Uniform2754ChainOrderedProofCohort40.lean`,
    `Cohort44.lean`), and the **marginal** (center-summed) `prefix_fold_row`
    (`src/Uniform2752PrefixFoldMoments.lean`, `src/Uniform2754LatePrefixBound.lean`).
* **On audited worker branch (`ef576b2410`, `109` modules):**
  * Full H0 + H + integer/spill assembly (`Uniform2752LargePort*.lean`,
    `Uniform2752LargeDirect.lean`, `Uniform2752LargeOriginalCaps.lean`,
    `Uniform2752LargeDateCaps.lean`, `Uniform2752LargeRetained.lean`).
  * Complete physical ticket-rate and marked-spill discharge (`Uniform2752Marked*.lean`:
    `physical_counts`, `necessary_resolution`, `central_run`, `exit_balance`,
    `partition`, `date_partition`, `sweep_unrestricted`, `early_unrestricted`,
    `unrestricted`).
  * Sweep 9-bracket reduction to `sweep_of_words` (`Uniform2752LargeSweepBudget.lean`,
    `Nine.lean`, `Matrix.lean`, `Walk.lean`, `Schedule.lean`, `Crossing.lean`,
    `Encoding.lean`, `Products.lean`, `Entries.lean`, `ProfileCap.lean`,
    `Words.lean`) and the standalone `Donor` combinatorics/incoming-strip library
    (`Donor.lean` through `Rows.lean`).

### 4.2 Inputs with **NO PRODUCER YET** (neither on `main` nor on any remote branch)

1. **To close `sweepRetained` (`78` rows, `46 ≤ q < edgeCut k`) via `sweep_of_words`:**
   * **Known-site wave witnesses for `q = 46..73`:** Kernel certificates
     `Cyclic.good q cap{q} u' d' xs = true` for the `28` loads `46..73` and the
     general-cap window lemma `W_K(s, 256)` (`Sites` §2 Lemma 1) proving that an
     unresolved regular slot `t ≤ 35` has `(s.big ∩ T).Nonempty ∨ c_t ≤ ∑_{x ∈ T ∩ s.small} w(x)`
     with `c_t > 0`.
   * **Complete-tree root bounds on slots `36..43`:** Lean proof of the shared-boundary
     recursion `V_{i+1} = p^2 + 2 p V_i + V_i^2 / p` (`t = 36..42`) and far-endpoint
     rule (`t = 43`) on `Event.regular`, avoiding date-`44` guard columns (§3.4).
   * **`Donor` process patch and physical bridge to `contact`:** Patch `lagProcess` /
     `lagVisit` (`§3.1`) and `frame_order` (`§3.2`), connect `Event.regular ∧ atPeak ∧ encode = h ∧ arrivalCode = y`
     via `Alias29ContactsDraw.draw` to `witnessed_labels` + `first_witness` (off-center
     labels) + initial-center exit legs + `event_price`, and prove the `1020`-column
     terminal guard bound `g e (h.2 10).1` (`D(h, b)` table from `Sites` §5).
   * **Concrete `(w, g)` rate/word tables and `evalBound` replay:** Certify the
     donor/rate recurrence (`P_s`, `P_G`, `R_k`, `h`, `A_t(w)`, `2^-112`-rounded
     `H_t` via `active_acquire` + `price_rows` + `weighted_pair` + `exit_sum`),
     instantiate `w : ℕ → Fin 11 → Words X_word` from the four block books
     (`255, 255, 1445, 2025`), and discharge `evalBound` across all `78 × 9 = 702`
     bracket evaluations.
2. **To close `firstRetained` (`51` rows, `29 ≤ q ≤ 45`, dates `0..25`) — zero Lean
   reduction modules exist yet beyond `heavy_of_retained` / `capped_early`:**
   * `Cyclic.good` kernel witnesses for `q = 29..45` and depth-`9` gap image bounds
     `M_h(G) ≤ 2^h |X_0| + C_h(q)` (`DeepFirstInterval.md` §2).
   * Private-cell large-interval sieve (`29,073` interval records + `3` complete
     triples), ordered small-list falling-factorial cover, endpoint discounts and
     erasure/remnant outgoing-head bounds (`DeepFirstInterval.md` §4), and post-`j`
     thinned-interval degree-`≤ 4` charges (`First` Lemmas 3, 3a, 7).
   * Near-endpoint single-modification split (free slot `j + f` vs compulsory
     arrival / immediate exit, `128` choices, `(V, Z)` two-vector 3-bit activity
     walk) and kernel evaluation against `firstPrice k (i+1)` (using 9 brackets at
     `(32, 29)` and 8 or 9 brackets elsewhere).
3. **To close `middleRetained` (`51` rows, `29 ≤ q ≤ 45`, dates `26..35`) — zero
   Lean reduction modules exist yet beyond `heavy_of_retained` / `capped_middle`:**
   * Terminal boundary extension `M_h(G) ≤ 2^h |X| + 2^(h-r)(K_{s+r} + q(2^r - 1)) ≤ C_h(q)`
     for the `850` `(q, j, h)` triples (`DeepMiddle.md` §1).
   * Guard-head lag-`9..16` increments (`+15/+3/+3/0` on triples, `+27/+63/+3/+3`
     otherwise; `DeepMiddle.md` §2) and kernel evaluation across the `10` middle
     dates (`8,160` cases, with bracket `4` at `(32, 29)`) against `midPrice k (i+1)`.
4. **To close `finalDate` (`408` triples, `29 ≤ q ≤ 45`, `36 ≤ j ≤ 43`) — zero
   Lean reduction modules exist yet on `ef576b2410` beyond `dateCap` totals:**
   * **Joint center-filtered prefix census (`DeepJointCensus.md`):** Refine
     `main`'s center-summed `census_le_prefix_general` to prove pointwise in
     `(c, π)` that `M c π ≤ N c π / 2^256`, replay the `408` pruned integer prefix
     folds `0 ≤ Y c π ≤ N c π` with `∑_{c, π} (N c π - Y c π) ≤ 2 E_0` (flagged in
     `DeepLargeClosure.md` §3 at `~8.77 × 10^9` edges as the primary 10-hour /
     24-GiB / 32-MiB gate risk unless initial layers are shared across `j`), and
     prove `∑_c N c π = numerators k q j π`.
   * **Finish basket and label-11 comparisons (`DeepFinal.md` §§1–4):** Connect
     `Cohort40` / `Cohort44` to the coefficientwise lane polynomial bound
     `R(v) e_d U / Q^(n+d)` (reinserting noncenter factors only, important at
     `j = 39` where the center constant is `0`), certify the stop-`40` (`45`
     `block4` rows + `15` `merged` invoice entries) and stop-`44` terminal tables
     `V(k, b)` and complete-path template multipliers `(A_d, C_d)`, prove the
     stop-`40` label-`11` population/leaf bound `B`, and check all `408` sums
     against `dateCap k (i+1) j`.
