# The ordered census chain (amine-s1)

The chain proves that the exact bucket process (a cover and q helper tickets against a target, over one 4-day block) is bounded by a census kernel the Lean evaluator computes exactly. Modules, in import order, all in this directory: `Uniform2754HighSourceOrderedHelper` (helper law, entry and kernel nonnegativity, block-kernel monotonicity); `OrderedChain` (generic chain with weights, next status, resolution flag; `entry`, `kernel`); `OrderedCoarse` (`Dominates`, `prod_dominates`, the cover and resolution laws, `resolved_le`); `OrderedKernelCoarse` (`pushforward`, `margP`, `kernel_coarse`); `OrderedLayer` (`dominates_sum_mono`, layer cake); `OrderedMarkov` and `OrderedSuper` (`EM`/`ET` n-step expectations, `ET_le_super` supersolution lemma); `OrderedTrue` (`fineP_le`); `OrderedFn` (`prod_dominates_fn`, product domination for nonnegative monotone functions); `OrderedStep` (statuses b/c/x, the sum-closure rows, the model value `vrec`, the abstract `TrueStep` with `TrueStepBounds`, and `oneStep`: one true day is bounded by the model value); `OrderedExp` (`trueExp_le`: four true days are bounded by `vrec`); `OrderedJoint` (the joint law on resolution vector times end status, `joint_dom`); `OrderedBucket` (`bucket_dom`, `mix_dom`, `modelBucket`); `OrderedCollapse` (`modelBucket_collapse`: `modelBucket` equals `kerEval`, the forward DP over helpers on (union of resolution vectors, companion count), for any start-status vector); `OrderedAssembly` (`blockDominance`: true bucket probability at most `kerEval`, from the two instances below). Open instances, both Event-level: `BucketLaw` (the true bucket probability is the sum over joint outcomes of the product of independent true laws, with the cover as index none) and `HelperBounds` (for every helper and win pattern a `TrueStep` meeting `TrueStepBounds` with the b, c and x row bounds, started at its status and the empty prefix). Python reference replays of the closure margin live in `Uniform2754OrderedKernelLoss.py` and primary's CH24 study scripts.

## Cone: first-cone-day union bound with pins

Setting. A required day `d` of the block is `Valid` if some single helper Direct-resolves it (`D_d`) or it is covered by the cone, `K_d` (the cone is a function of the helpers' LATER moves, depth up to 45 - t, the same bits that drive their later Direct resolutions). `E_R` = every day of `R` is `Valid`. Two readings were rejected: the virtual extra helper (index none) with a joint row conditional on all q histories is not sound, because it needs the real helpers' later row bounds to hold conditionally on `K_d = 1`, a joint law, and a correlated day breaks the one-step supersolution inequality; the additive charge `trueValue <= directValue + kappaBlock * Fmax` (`ConeSplit`, `blockDominanceCone`, accepted as lemmas) is vacuous in cost, since dropping the other required days frees the block (row mass 1e-7 .. 0.8 against 1).

Decomposition (first non-Direct day). `E_R subset E^D_R union (union over d in R of [E^D_(R before d) and K_d and E_(R after d)])`. The first term is the Direct part, covered by `blockDominance`. For the others the needed inequality is the product across the cut at date `d`:
`(I_d)  P(E^D_(R before d) and K_d and E_(R after d) | F_(d-1)) <= kap_d * P-hat(E^D_(R before d)) * V_(after d)`.
Keeping `E_(R after d)` is what makes it sound-but-expensive; dropping it is the vacuous additive reading; and (I_d) is false in general without a correlation control (a helper at a cone node is near the target's path, `rateAfter 1 = 1/2`).

Proof of (I_d) by PINS. `K_d` is a union over pins: ordered pairs of DISTINCT helpers `(i, j)` sitting at cone nodes `a`, `b` at times `t_a`, `t_b` (Catalan many, grouped by age class). Given a pin, the later moves of the pinned helpers are fresh (`Exposed k t_a`), so
`P(E_(R after d) | history, pin) <= V_(after d)(i and j released with tags t_a, t_b, the other helpers unchanged)`,
using the tagged rows of the released helper (`aliasTagged`, `ageRate`, ages capped as in `Window`). Hence
`P(K_d and E_(R after d) | F_(d-1)) <= sum over pins P(pin | F_(d-1)) * V_(after d)[i, j released]`,
and `P(pin)` is the product of two alias bounds (`aliasWide`, `aliasTagged`) by the product structure of the bucket. Only `Exposed` and conditional row bounds are used: no correlation inequality. Accumulator: a per-day count of pinned helpers capped at 2, instead of a union.

Open day obligations across blocks. Pins can fall after the block (depth up to 45 - t). While the pin times lie inside the frate-reachable horizon the open-day obligation is carried in the `Window` state (one more field per open day); the tail beyond the cutoff is charged as an additive reserve.

Event lemma (to be proved against the Event library; statement fixed here).
`cone_two_helpers`: for a bucket `b : Bucket n`, target `x`, day `t`: `Event.valid k b x t` and not `Direct t` for any helper (`not (exists i, Direct (b i) t)`) imply there exist DISTINCT helpers `i != j` and cone nodes `a`, `b'` of the target's cone at day `t`, at times `t_a`, `t_b` with `(Event.path k (b i)).site t_a = a` and `(Event.path k (b j)).site t_b = b'` (the alias offsets of the node), and `a`, `b'` are the two children of one node of the `Joined` recursion. Deterministic, no probability.

Lean statement (to follow the pricing): `(I_d)` in pin form against `TrueStepBounds` of a released helper: for every history `h` of a released helper with tag `s` and every later day `d'`, the bounds of `releasedBounds`; the combination is `pinBound`: `P(E_(R after d) | history, pin) <= vrec ... (released)` by `oneStep` applied to the released rows.

## Pin statements for rabatelr-1 (Lean code blocks)

Names as on the shared tip (`Event.valid`, `Event.path`, `Event.tapes`, `Bucket`, `Sibling`, `Joined`, `Event.digits`) and `resolves` from `Uniform2754HighSourceOrderedEventObligationsDraft.lean`.
Both are Event lemmas, no probability.  Binder details of `Joined` follow `Uniform2754HighSourceActions.lean` (`Joined (Event.tapes k b) h t s`); if a binder needs adjusting, adjust it there, the content is fixed by the prose above.

```lean
/-- A cone node of the target's day `t`: `s` at height `h` is joined `h` steps after the date `t + 1`
at the sibling site of the target on day `t`. -/
def ConeNode (k : Fin 3) {n : ℕ} (b : Bucket n) (x : Ticket) (t h : ℕ) (s : Site) : Prop :=
  Joined (Event.tapes k b) h (t + 1) s ∧ s = Sibling (Event.path k x) t ∨ ∃ s', ConeNode k b x t (h + 1) s'

/-- `cone_two_helpers`: a valid day with no Direct helper is covered by two distinct helpers sitting at two
cone nodes that are the two children of one node of the `Joined` recursion, at their alias offsets. -/
theorem cone_two_helpers (k : Fin 3) {n : ℕ} (b : Bucket n) (x : Ticket) (t : ℕ) (ht : t < 44)
    (hv : Event.valid k b x t) (hnd : ∀ i, ¬ resolves k x (b i) t) :
    ∃ (i j : Fin n) (h : ℕ) (a c : Site) (ta tc : ℕ), i ≠ j ∧
      (Event.path k (b i)).site ta = a ∧ (Event.path k (b j)).site tc = c ∧
      ConeNode k b x t h a ∧ ConeNode k b x t h c ∧ a ≠ c := by
  sorry

/-- `pin_offset`: a helper that sits at a cone node of day `d` on date `s` (a pin) can neither Direct-resolve
nor stand on the target's site for the rest of the block (`s ≤ u ≤ t0 + 4`), so the `x`-like absorbing row
of `TrueStepBounds.abs_row` is exact.  Window: offset at the pin date `1 ≤ |e| ≤ 2^(l+1) - 1` (Visited pin),
`0 ≤ |e| ≤ 2^(l+1)` (Sent pin, offset 0 being the companion row, excluded), inert before `d + 10`. -/
theorem pin_offset (k : Fin 3) {n : ℕ} (b : Bucket n) (x : Ticket) (t0 : ℕ) (d : Fin 4) (s : ℕ) (h : ℕ)
    (y : Ticket) (hs : t0 ≤ s) (hsd : s < t0 + 4)
    (hpin : ConeNode k b x (t0 + d.val) h ((Event.path k y).site s))
    (hnc : (Event.path k y).site s ≠ (Event.path k x).site s) :
    ∀ u, s ≤ u → u ≤ t0 + 4 →
      ¬ resolves k x y u ∧ (Event.path k y).site u ≠ (Event.path k x).site u := by
  sorry
```

(These two blocks are DRAFT statements with `sorry`, headed as Event obligations; nothing here is offered for integration.)

## State counts for the time gate

Evaluator state per helper count `n` (the table `dp` / `dpP`):
* before (accepted `Collapse`, `Res × ℕ`): `2^4 x (n + 1) = 16 (n + 1)` states.
* after (`OrderedPin`, `PAcc = Res × ℕ × (Fin 4 -> Fin 3)`, per-day pin count capped at 2): `2^4 x (n + 1) x 3^4 = 1296 (n + 1)` states, factor 81.
The accumulator step is still a single `accStepP`; the extra work per state is one capped increment per day.

## Event-level block dominance: the final theorem and its open inputs

`EventObl.eventBlockDominance` (`Uniform2754HighSourceOrderedEventFinal.lean`) proves
`P <= kerEvalP Rd pd F' C (Lh Rw patW s0)` for the Event bucket.  The law-form `blockDominanceP` (with
`HelperBounds.law`) is SUPERSEDED for the Event instance by `blockDominancePD` (with `HelperBoundsD.dom`): the iterated
coarse kernel reproduces the one-step marginals of the site-free history process but not its path probabilities, so the
true law is linked to the model by telescoping the true masses (`EventProcess.proc_le` / `proc_dom`), not by `ET`.
`blockDominanceP` and `HelperBounds` stay (accepted, unchanged) for any process that is Markov in its coarse history.

Chain of files: Kernel, Companion, Ratio, BStatus, BGeneric, BRows, BBounds, BCorollaries, Process, Assembly, Final.

### Form that bucket_factor must take

`BucketLawP Rd pd F C P trueLaw`: `P = sum over f of (prod over o of trueLaw o (f o)) * GfunP Rd pd F f`, `trueLaw`
nonnegative, `trueLaw none` bounded by `CoverBounds C`.  That is a MIXTURE OF PRODUCTS of the individual helper laws
(`prod_dominates_fn` / `dominates_sum` apply per helper).  Delivered by the box form (EventObligations 2.1): uniform product law on `Ticket^q`, box
conditioning, `trueLaw (some i) z = P(H i, outRE = z) / P(H i)` with the box factor `prod P(H i)` carried outside.
In `eventBlockDominance` this law is `(sum over patterns, histories of M_4 * ptInd) / P(Hi i)` (hypothesis `hlaw`).

### Open-input table

| Input | Where it enters | Supplied by |
|---|---|---|
| Box law `BucketLawP` (`bucket_factor`) | `h1` | leader (EventObligations 2.1) |
| Row bounds, pending helper | `hb` via `pendingBounds` | alias lemma `aliasWide`; leaf `hind`; leaves below |
| Row bounds, released helper | `hb` via `releasedBounds` | alias lemma `aliasAfter` (Hi exposed at `s <= t0`); leaves below |
| Row bounds, companion | `hb` via `companionBounds` | leaf `hcmp`, `hdep` (only for a helper that was on the site at `s < t` and left) |
| Row bounds, departed | `hb` via `divergedBounds` | leaf `hgone` |
| `BLeaf`: `start_off`, `start_nopin`, `noRA`, `pin_not_resolve`, `resolved_inert`, `departed`, `pinned_inert` | `bBounds` | rabatelr-1 (cone geometry: `ConeNode`, `Touches`, `pin_offset`, `resolved_inert`, `departed`) |
| `Sres`, `Sarr` (at most 2 sites each) | `bBounds_alias` | leaf `resolveSites` |
| Pin site sets `PS e t` and `\|union_e PS e t\| <= 3 (2^(t - t0) - 1)` | `etaOf`, `hpin` | rabatelr-1 (`ConeNode`); N_t = 3, 9, 21, 45 |
| `hwin`: pattern `pat d = decide (digits x <= digits y)` on `Hi` | all four | by definition of the pattern |
| `hexp`: `Exposed k t0 Hi` | all four | construction of `Hi` |
| `hw`: `P(W_pat) = patW pat * P(Hi i)` | `eventBlockDominance` | leaf `patIndep` (real obligation: one global pattern law, independent of `Hi`) |
| Row hypotheses `alpha >= rho_res / (1 - eps)`, `beta`, `pin` | `Rw i pat` | pricing (eps_d = sum over j < d of eta_j) |
| `hPos`: `0 < P(Hi i)` | `eventBlockDominance` | the helper's event is nonempty |
| Start facts | `h0W` | proved: `bData_start`, `compData_start_c`, `compData_start_x` |
| cross-block chaining: route-only boundary or date-independence of digits | the step from one block to the next (open) | the conditioning on earlier blocks' outcomes involves digits at earlier dates; either use only route information at the block boundary or prove that digits at different dates are independent under the rank decoding |
| `hHi`: `y.1 = y'.1 -> (Hi y <-> Hi y')` (route-only entry condition) | `hw_of_route` (`EventPattern`) | ruled by the leader: the helper's entry state is a site / route statement |

## Cross-block chaining: design (amine-s1, no Lean yet)

### Facts read from the sources (tip)
* `Ticket = Route x Ranks`, `Route = Fin 64 x Fin (2^46)`, `Ranks = Fin (255^15)`; `Event.path` / `Event.turn` read the route only, `Event.digits y = Paths.ordinary (splitRanks y.2).1`.
* `Vector11 := (i : Fin 11) -> Fin (radix i)` (Alias29PathRanks), `splitRanks : Ranks ~ Vector11 x Fin 255` (an `Equiv`, so the uniform law on `Ranks` is the PRODUCT of the uniform laws).
  `ordinary v t = digitAt _ (v (t/4)) t` (Alias29PathWord): the digit at date `t` is read from component `t/4` ONLY.
* Hence: the digits of dates `4m .. 4m+3` (one 4-aligned block) are a function of component `m` of `Vector11`, the components are independent of each other and of the route.  The pattern law of a block is the law of one component (the joint `patLaw` over four days already is that), and patterns of different blocks are independent and independent of every route event.  **Date-independence of digits holds structurally for 4-aligned blocks; no new probability is needed**, only an `Equiv`-transport of `prob_prod` (Ticket ~ Route x Vector11 x Fin 255).  The partial first block (days `i < t < 4*ceil`) reads the same component as its complete continuation, so it is aligned too.  Question to the leader: confirm that every block of the pipeline starts at a multiple of 4 (the suffix runs `i < t < 44`, 44 = 4 x 11).

### (1) Composition and the boundary conditioning
What cannot be done: condition on the exact route prefix (positions) at `t0 + 4` and apply the next block to it.  The rows of a released helper hold for events EXPOSED at its tag (`aliasAfter`), those of a pending helper for events independent of the later site (`hind`, rate `rateWide`); an exact position destroys both (a helper next to the target has rate 1/2).  Conditioning on `BlockValid` (which pushes helpers towards the target) would also break them.
What can be done (the same device as inside a block): sum over the OUTCOME vector.  `dayCover` already gives `BlockValid_m` inside `{G_m(outU(b i)) = 1}`, a function of the per-helper outcomes `out_i = (Direct bits of block m, end status stB)`.  So
`P(history H and BlockValid_m and Rest_{m+1}) <= sum over f in A_m of  P( and_i (H_i and out_i = f_i)  and Rest_{m+1} )`
and each `H'_i(f_i) = H_i and out_i = f_i` is again a BOX event (independent helpers).  Induction hypothesis `IH_{m+1}`: for every box `H'` in the class `Cls_{m+1}` (below), `P(history H' and Rest_{m+1}) <= (prod_i P(H'_i)) * V_{m+1}(entry state of H')`.  Then
`P(...) <= sum_f [f in A_m] (prod_i P(H_i and out_i = f_i)) * V_{m+1}(e(f))` = `avg(ind(history H and BlockValid_m) * F(end statuses))` with `F e = V_{m+1}(countC e, ...)`: exactly the left side of `realBlock_le`.  So one block bound per step, `IH` closes the induction, and no conditional probability and no exact prefix is used.
Class `Cls_{m+1}`: a box `H'` whose slot `i` has a TYPE read from its end status in block `m`, with the alias hypotheses of that type for the dates of block `m+1`:
  `c` (on the target's site at `t0'`): `hcmp`, `companionBounds`;
  `x` / `p l` (left the site / pinned): `divergedBounds`-type, rate 0 while younger than 10 days (rule (D)), `2 rateAfter` afterwards;
  `b` (never touched): `pendingBounds` or `releasedBounds` through the ratio device (`ratio_le`, factor `1/(1 - eps)`), where `eps` now accumulates over ALL earlier dates of the history (`epsB` over the whole prefix, not only the block).
The class closure lemma is per type and is a leaf: `H_i and out_i = f_i` has the alias property of the type of `e(f_i)` for the dates `>= t0'`.  It is the multi-block form of `BLeaf.departed / resolved_inert / pinned_inert` and of the (C) ratio; it is geometry plus `base_mass`, not new probability.
Route-only boundary: NOT needed.  `H'_i` contains the Direct bits of block `m` (digits of component `m`) but `patIndep` for block `m+1` needs independence of `H'_i` and component `m+1` only, which holds because `H'_i` depends on the route and on components `<= m` (product structure above).  So `hw_of_route` generalises to `hw_of_coords`: `Hi` independent of component `m+1`.

### (2) The late-only term
`dayCover_split` gives `real <= GfunP term + late-only term` per block.  Additive charge (`kappa_late * Fmax` per block) is the reading already rejected as vacuous (OrderedChain.md, Cone): dropping the other required days frees the block.  Recommended: the FLAG, carried in the continuation.  A late-only day `d` of block `m` stays in the required set of block `m+1` as an OPEN day: it cannot be Direct-resolved later (`resolves y t` reads the date `t` only), so it is covered iff at least two helpers are pinned for it in a later block.  Lean cost, additive: generalise the day index of `Rd`, `pd`, `GfunP` from `Fin 4` to `Fin 4 + O` (`O` the open days, a finite type), the Direct bit of an open day is constantly false; `dayCover` / `dayCover_split` generalise verbatim (`ConeCounted` over the index sum, `PinRecorded` per open day with the pin dates in the later block); the continuation `F'` takes the open-day set as an extra argument (the Window field).  Open days that survive to the end of the horizon, or whose pins fall beyond the frate cutoff, are charged by the tail reserve once (an additive `kappa_tail`, one constant, priced by the leader).  Simplicity ranking: additive (zero new Lean, vacuous cost) < flag (index-sum generalisation, ~3 files, the honest cost).  If the pricing run shows the late-only mass is tiny at every block, the additive form is enough and the flag can wait; the size decides, as you said.

### (3) What the pipeline needs: the multi-block statement
Blocks `m = 0 .. M-1` (4-aligned, the first partial): dates `t_m`, required days `Rd_m = {d | i < t_m + d < 44}`, pin patterns `pd_m`, rows `Rw_m`, `F'_m`.  Model values (backward): `V_M = 1` (or the tail reserve), `V_m(s) = kerEvalP Rd_m pd_m (V_{m+1} o state) C_m (Lh Rw_m(s) patLaw s0_m(s))`, `power z = V_0(entry z)`.
Target (what `Contract.price` consumes; `tailCost Q H = probability (history H and Q b)`):
`theorem multiBlock (H : Box n) (hcls : H in Cls_0) : probability (fun b => history H b and (forall t, i < t -> t < 44 -> Event.valid k b x t)) <= (prod_i probability (H i)) * V_0(entry H)`
and `price` follows by `tailCost (suffix ..) H <= tailCost-valid-part * lastFactor` (`GuardPrice`, outside the chain).  `IH_m` is the same statement for the boxes of `Cls_m` and the suffix starting at `t_m`; the step is `realBlock_le` (sum over `f`, class closure per type) and the base `IH_M` is the tail.  Hypotheses of the whole theorem: per block the open-input table of the block theorem, plus the class closure leaf (per type) and the leaf `hw_of_coords` (proved from the product structure).

### Class list `Cls_{m+1}` (row used, and the model quantity that dominates it)
The model's boundary state is the companion count `c = countC e` only (model_snapshot.py).  A slot of `Cls_{m+1}` is `H'_i = H_i and out_i = f_i`, typed by the end status `e_i = f_i.e`; every type uses a row bound and the model must charge at least that row (rows are dominated, not carried):

| end status `e_i` | helper of block `m+1` | rows used (Lean) | dominated by the model's |
|---|---|---|---|
| `c` (on the site at `t0'`) | companion | `companionBounds` (c rows exact: 1/2 divergence, 1/2 follow; `hdep` for a helper that was on the site and left) | `c` row of `rowW` (exact, no slack) |
| `x`, age `a` since leaving (`a` = dates since the departure) | departed | `divergedBounds` while `a < 10` (`hgone`), then `releasedBounds` with `r t = rateAfter (t - s)` | `abs_row` (rate 0) while young; once `a >= 10` the `b` row with `alpha, beta = 2 rateAfter (a)` which the model bounds by the released row at the boundary (monotone: `rateAfter` decreases with age, so the boundary row dominates every older age) |
| `p l` (pinned, label `l`, age `a`) | pinned | `abs_row` (pinned helper inert for the rest of its block, Visited to `d+10`, Sent to `d+9`, `pin_offset`), then as `x` | `abs_row`; the pin counts in `pinN`, so the model's pin pattern `pd` of the earlier block already charges it |
| `b`, never on the site, never pinned (pending) | pending | `pendingBounds`: `r = rateWide k`, `hal` from `hind`, factor `1/(1 - eps)` with `eps` accumulated over ALL earlier dates of the history | `b` row with `alpha = 2 rateWide / (1 - eps_total)`; the model uses the largest `eps` over the horizon (one constant per cell), because `eps_d` increases with `d` and the row must dominate every block |
| `b` with a resolved bit in an earlier block | released at the date of the bit | `releasedBounds` with the tag `s` = that date; by (B) the helper is inert for the rest of that block | `b` row with `2 rateAfter (t - s) / (1 - eps)`; the model charges the tag-free row of the YOUNGEST allowed age at the boundary (age 1), dominating every actual age |
The model state keeps `c` only: the per-type data (age, `eps`, pin age) never enter `V_{m+1}`; each is absorbed by taking, in the row of `Rw_{m+1}` for a non-companion slot, the maximum over the types that can occur (the youngest age and the largest `eps`).  The price of that coarsening is exactly what the pricing run of the leader measures (one row per class, not per history).

Pricing ruling on the class list (leader, 18 Dec): the model has ONE background rate for every non-companion slot, `alpha_d = 2 frate(u, t)`, `beta_d = frate(u, t)`, `frate = ceil(u 2^t / 2049) / (u 2^t)` (about 2^-11 late in the cell), 0 while `u 2^t <= 1024`.  So the maximum over the types in the non-companion rows of `Rw_{m+1}` is `2 frate`.  It holds exactly when released / departed / pinned helpers use rate 0 up to and including age 10 and `2 rateAfter (age) <= 2 frate` from age 11 on (`rateAfter 11 = 2^-11`): the departed-helper geometry gives the first possible resolution at `d + 11`, so the age-10 term `2 rateAfter 10 = 2^-9` never appears in the rows.  Consequences: the class closure leaf for the types `x`, `p`, released states: no resolve, no arrive, no pin before age 11; pending: `rateWide <= frate` is a lemma to add to the open-input table; the accumulated `eps` is the only excess over the model (factor at most 1.0194 with the `N_t` bound).

## Whole cell: `multiBlock` and the open inputs (amine)
`OrderedEventCell.lean`: `boundary_kerEval_coords` (variant of `boundary_kerEval`: `H i` may depend on the route and on every `Vector11` component except `mF`, `t0 = 4 mF`; uses `hw_of_coords`), `block_step_coords` (`block_step` for it), `StepHyp`, `multiBlock`.  `multiBlock` is `multi_induct` with `Rest m = BlockValid_m and Rest (m+1)`; its step hypothesis for block `m` and box `H` is `block_step_coords`.

Open inputs per block `m` (the hypotheses of `block_step_coords`; nothing is hidden):
| input | content | where it comes from |
|---|---|---|
| `hcone` | `ConeCounted` for `H` (the cone leaves: `LatePinLeaf` etc.) | rabatelr-1 (geometry), `coneCounted_of_leaves` |
| `hHc` | `H i` depends on the route and the components other than `mF` only | by construction of the class (the box `H_i and outU = f_i` of block `m - 1` is of this form: `outU` reads components `<= m - 1` and the route) |
| `hPos` | `0 < P(H i)` | class definition |
| `D`, `hW`, `hout`, `h0`, `hs`, `hpre`, `h0W` | the conditional process of the helper of block `m` in `H_i` | `bData` and its readout (`hist_stat_eq_stB`, `outU_eq_hist`) |
| `hR`, `hb` | the rows of the class `Cls_m` and their `TrueStepBounds` | `bBounds_alias`, `releasedBounds`, `pendingBounds` per type; the pricing rule: rate 0 through age 10, `2 rateAfter` from age 11, max over types = `2 frate`; open: `rateWide <= frate` |
| `hF`, `hF0`, `hC`, `hcover` | `F e = F' (countC e)`, nonnegativity, cover reserve | model, `CoverReserve` |
| `hclosure` (inside `hnext`) | the box `H_i and outU = f_i`, `f` in the support, is in `Cls_{m+1}` and `V_{m+1}` of it is `F (end statuses of f)` | the class closure leaf, per type (geometry + `base_mass`) |
| `base` | `BoxIH` at the tail `M` (`V_M = 1` or the tail reserve) | tail |
| `hRest` | `Rest m = BlockValid_m and Rest (m+1)` | definition |
Not yet in: the open-day flag (late-only term, deferred), `rateWide <= frate`.

## Open inputs, update (amine, 18 Dec)
Closed since the table above (all accepted): `WideZero` (`wide_zero_res/arr`: no alias for `width k * 2^t <= 1024`, `rateWide = frate` beyond: the model's 0 is a geometric fact), `Closure` / `Closure3` (the class closure leaf in reference-date form for `x`, `p l` and resolved `b`, `Inert ref`, `t0 - 1 <= ref <= t0 + 3`; inert through the next block, released with tag `ref` from the block after next: rate 0 through age 10, `2 rateAfter (t - ref)` after).
Written, awaiting replay: `pendingBounds_frate` (pending rows `2 frate / (1 - eps)`; bad events and pin row stay at `rateWide`).
Still open:
| input | content | owner |
|---|---|---|
| `hcone` | `ConeCounted` per class box (`LatePinLeaf` etc.) | rabatelr-1 |
| pin row at the model rate | the pin site `PS e t` is not an alias parent; `wide_zero` does not apply; geometry for the pin row of the model (`f1`) needed if the pin row is to drop below `rateWide` | leader |
| `ClosureLeaf3` per box | the leaf is a hypothesis; its geometry is `Departed.md` sections 1 and "Pinned helpers" | leader / rabatelr-1 |
| tail `BoxIH` at `M` | `V_M = 1` or the tail reserve | pricing |
| open-day flag | late-only term, `Fin (4 + O)` generalisation | deferred behind the late-only pricing |
