# The ordered census chain

**Target.** This note concerns the few-time-signature price lines, which the 2,753 line and the 2,752 candidate both keep; no checklist item names it, the Documents table of [CHECKLIST.md](CHECKLIST.md) gives its owner as [CARRIED_ARGUMENTS.md](CARRIED_ARGUMENTS.md), and its modules are in the `HighSource` prefix, which has no root among the checklist items (CHECKLIST.md, "Second pass, branch roots overlaid"). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

The chain proves that the exact bucket process (a cover and q helper tickets against a target, over one 4-day block) is bounded by a census kernel the Lean evaluator computes exactly. Modules, in import order, all in `src/`: `Uniform2754HighSourceOrderedHelper` (helper law, entry and kernel nonnegativity, block-kernel monotonicity); `OrderedChain` (generic chain with weights, next status, resolution flag; `entry`, `kernel`); `OrderedCoarse` (`Dominates`, `prod_dominates`, the cover and resolution laws, `resolved_le`); `OrderedKernelCoarse` (`pushforward`, `margP`, `kernel_coarse`); `OrderedLayer` (`dominates_sum_mono`, layer cake); `OrderedMarkov` and `OrderedSuper` (`EM`/`ET` n-step expectations, `ET_le_super` supersolution lemma); `OrderedTrue` (`fineP_le`); `OrderedFn` (`prod_dominates_fn`, product domination for nonnegative monotone functions); `OrderedStep` (statuses b/c/x, the sum-closure rows, the model value `vrec`, the abstract `TrueStep` with `TrueStepBounds`, and `oneStep`: one true day is bounded by the model value); `OrderedExp` (`trueExp_le`: four true days are bounded by `vrec`); `OrderedJoint` (the joint law on resolution vector times end status, `joint_dom`); `OrderedBucket` (`bucket_dom`, `mix_dom`, `modelBucket`); `OrderedCollapse` (`modelBucket_collapse`: `modelBucket` equals `kerEval`, the forward DP over helpers on (union of resolution vectors, companion count), for any start-status vector); `OrderedAssembly` (`blockDominance`: true bucket probability at most `kerEval`, from the two instances below). Open instances, both Event-level: `BucketLaw` (the true bucket probability is the sum over joint outcomes of the product of independent true laws, with the cover as index none) and `HelperBounds` (for every helper and win pattern a `TrueStep` meeting `TrueStepBounds` with the b, c and x row bounds, started at its status and the empty prefix). Python reference replays of the closure margin live in `Uniform2754OrderedKernelLoss.py` and primary's CH24 study scripts (neither is in the public tree).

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
| `ClosureLeaf3` per box | the leaf is a hypothesis; its geometry is `Departed.md` (not in this repository) sections 1 and "Pinned helpers" | leader / rabatelr-1 |
| tail `BoxIH` at `M` | `V_M = 1` or the tail reserve | pricing |
| open-day flag | late-only term, `Fin (4 + O)` generalisation | deferred behind the late-only pricing |

## The tail: base case `V_M` of `multiBlock` (amine, 18 Dec; design, no Lean yet)

**Correction first.** Section "(3) What the pipeline needs" above says the price follows from `tailCost (suffix ..) H <= (multiBlock bound) * lastFactor`, "Guard factor outside the chain".  That product is NOT a theorem: the valid part and the Guard part use the same helpers, so `P(valid and Guard) <= P(valid) * lastFactor` has no proof (and `lastCost` below does not give it).  Retracted.  What exists and what the base case needs:

### What the event is
`Event.regular = (forall j < 44, Event.valid k a x j) and Guard (Event.terminal k o a) (Event.terminal k x)` (Alias29ExternalEvent.lean:79).  `multiBlock` is the first conjunct (blocks `0 .. M-1`, `Rest 0`).  The second conjunct is the tail.
`Event.terminal k y = endAt (path k y) (last y)`: an `End` = (site at date 44, turn `u` at 44, turn `v` at 45, `GuardWord` read from `last y`, the `Fin 255` component of `splitRanks`; the blocks read only `Vector11`, so the word is independent of every block).  `Guard a b = (exists h, GuardS) and (exists h, GuardT) and ((exists h, GuardR) or (forall v, exists h, GuardX v))` (Alias29ContactsGuard.lean:153).  Atoms `GuardR/S/T/X` are monotone in the set of helpers: more helpers can only satisfy more atoms.

### What the existing Lean charges at the tail
* `lastCost` (GuardPrice.lean): `tailCost (suffix k n x i) H <= P(history H) * lastFactor n`, `lastFactor n = n/2048 + n^2/2048^2` (`0.01436` at `n = 29`, `0.03692` at `n = 73`).  Hypothesis `free : forall a, Exposed k 34 (H a)`: the ORIGINAL box (release times `<= 34`).  Proof drops the valid part and counts only a `Pair` at the central parent or two distinct alternate parents at date 45 (`lastPairOfGuard`).  It gives NO credit for the valid part ("no credit relative to the archived estimates", Contract.md).
* So today the tail is `lastFactor` ALONE, not combined with `multiBlock`.  It does not apply to a chained box: `H'` carries history through date 44, which is not `Exposed 34`.

### What the model charges
`model_snapshot.py` `guard_vector(u, q)[c]` (`:137`): `Pr(Guard | c companions at date 44, q - c background)`, evaluated as the terminal kernel after block 10.  Per codebook triple `(ta, tb, tc)`:
* companion: directions at 44 and 45 and the word uniform; the three atom flags `(Sx, Tx, R)` from `GuardR/S/T` against the target's end (counts `cnt[(Sx, Tx, R)]` over the codebook `G`);
* background: each prescribed end site is met with probability `gam = 2 * prem * frate(u, 44)` (two preimages at date 44; `prem = 2`), the `R` atom with `(1 - 2 gam)` for the double site;
* inclusion-exclusion over `J subset {S, T, R}`: `sum_J (-1)^|J| noneC(J)^c noneB(J)^(q - c)`, averaged over `G`.
This is the exact probability of the three atoms under independent helpers with these atom laws; `V_M(c) = guard_vector(u, q)[c]`.

### The Lean statement the base case needs
`BoxIH (Cls M) (Rest M) (V M)` with `Rest M b := Guard (Event.terminal k o b) (Event.terminal k x)` and `V M H := guardVec u q (countC (end statuses of H))`:
`guard_base : H' in Cls_M -> P(history H' and Guard) <= P(history H') * guardVec (countC e(H'))`.
Proof shape (generic, no Event until the leaves):
1. `monotone_dom` (pure probability): independent slots, per-slot atom vector `A_i in {0,1}^3` (or the X atoms), each slot's law dominated pointwise-in-the-up-set by the model law; a monotone predicate of the atom vectors then has probability at most the model value.  (Same device as `proc_dom`/`blockDominancePD`; the value is the inclusion-exclusion sum, i.e. `guardVec`.)
2. Leaves per slot type of `Cls_M` (end status at date 44 from block 10):
   * `c` (companion): atom law EXACT and independent of the history `H'_i`: `turn 44`, `turn 45` and `last y` are independent of everything read by the blocks (route bits 44, 45 and the `Fin 255` component); needs `hw_of_coords`-type independence for the route bits.
   * `x`, `p l`, resolved `b`: `ClosureLeaf3` gives inert until `ref + 10 >= 45` for `ref >= 35` (the last two blocks); older ones are released helpers with the tag rate.  Atom hit only via the background alias bound.
   * `b` pending: atom hit probability `<= 2 * prem * rate(44) / (1 - eps)` with `eps` over all earlier dates (the ratio device, one more date).
3. The row for the background atom `gam` at date 44 is `2 * rateWide k 44 / (1 - eps)` (or `rateAfter`), with `wide_zero` not applicable (`u 2^44` is far above 1024).
Open for the pricing side: which `prem` and `eps` the model uses at date 44 (`frate(u, 44)` without `1/(1 - eps)`: the same `eps` coarsening as the block rows).

### Open days at the horizon
The late-only term of block 10 (and 9): a day `d` of block `m` covered only by a pin falling after the block can have its pins at dates up to `45` (cone depth `<= 45 - t`).  At the horizon these pins are exactly the cone nodes the Guard atoms (`Pair` at date 45) look at.  Not designed here: it stays with the deferred open-day flag; for `V_M` I assume the open days are charged by the late-only pricing, as for any block.

### Plan
(a) `monotone_dom` + the inclusion-exclusion evaluation `guardVec` (stdlib Python replay of `guard_vector` for `u, q` of the pipeline cells in Fractions, to pin down the exact model value); (b) `guard_base` with the slot leaves as hypotheses.  Question to the leader: confirm `V_M = guard_vector[c]` (model value at date 44) rather than `lastFactor`, and whether the Guard conjunct enters `Rest M` as written.

## Day cover by minimal covers: design (amine, 18 Dec; replaces "covered iff two helpers pinned in the in-block cone")

**Why.** The two-helper summary relaxes the price by about 3e4 on the census chain.  The old model's price is the union over the MINIMAL COVERS of the sibling subtree of one valid day; 86 percent of the mass sits at covers with two cells.

**The object (Joined, Alias29ContactsRepair.lean:43-45).**  `Joined p 0 t x = Visited p t x`; `Joined p (n+1) t x = forall b, Joined p n (t+1) (step x b) or Sent p t (step x b)`.  `Valid d` (not `GoodSend`) means `Joined p (45-d) (d+1) (Sibling w d)`: the tree below the sibling, depth `45-d`, leaves at date 46.  Every branch is closed by a witness: a helper visiting the node (leaf) or sent to the child (any depth).

**(A) `cover_le`.**  A cover of the depth-`n` subtree is a cut: `Cover 0 = Unit`, `Cover (n+1) = Bool -> Option (Cover n)` (`none` = the branch is closed by a `Sent` cell, `some` = it continues).  `Cover.cells n c t x` lists the cells: `Sent t' (step ..)` for closed branches, `Visited t' y` for the leaves.  `cover_le`: `Joined p n t x` implies `exists c, forall cell in cells c t x, cell.holds p`.  (Lean: `Uniform2754HighSourceOrderedCoverLe.lean`, pure combinatorics, no probability.)  `numCovers 0 = 1`, `numCovers (n+1) = (1 + numCovers n)^2`: Catalan-like, finite.  Then the day's mass is at most the sum over covers `c` of `P(all cells of c witnessed)`, where each cell is a distinct helper at its date (a cut meets every root-to-leaf path once, so distinct cells have distinct (date, site) pairs).  This is the model's price; it uses no two-helper truncation.

**(B) Split at a block boundary `T` (`split_joined`).**  For `t <= T <= t + n`: `Joined p n t x` gives a list of witnessed `Sent` cells, each dated before `T`, and a list of frontier sites at date `T`, each `Joined p (t+n-T) T s`.  No `Visited` cell occurs before the leaves (leaf date `t+n`; the node at `T = t+n` is itself a frontier node).  The block step charges the in-block cells, the frontier is carried.

**What the boundary state carries.**  The frontier sites are too many to keep (up to `2^(T-d-1)` per open day).  They are not needed: every frontier node of every open day has the same remaining depth `46 - T` (all leaves sit at date 46), and the later block prices a node by the rate of each cell at its date (`frate` is a function of the date, not of the site), with distinct helpers per cell.  So the summary per open day `d` is the COUNT `m_d` of open frontier nodes, a number in `0 .. 2^(T-d-1)`; and the depth is a function of `T`.  The next block's charge for `m_d` open nodes is the same sum over covers, taken independently per node (a product over nodes).  Hence the open-day flag of the earlier design (`Fin (4+O)`) becomes a pair (day, `m_d`): `O` open days times a count, instead of a flag.  Joint pricing across days uses the distinct-helper rule already in the model.

**Caveats (to be priced by primary).**  (1) Distinctness: two different days may use the same helper as a cell; the union bound over all (day, cover) pairs is valid regardless, the product across cells of one cover needs distinct helpers, which the cut gives.  (2) The count `m_d` has a prior over the covers of the in-block part: the number of covers with `m` open nodes at depth `T-d-1` and the in-block cells is a polynomial in the cell rates (generating function); I have not computed it.  (3) Dates of `Sent` cells run to 45, so the last block closes everything.

## Open inputs for the cover route (amine, 18 Dec)

| Piece | State |
|---|---|
| `cover_le`, `split_joined` (CoverLe) | closed, accepted |
| `BCover`, `split_cover`, `bw` / `bsum` / `sum_bw`, `prob_le_sum` (CoverSplit) | closed, accepted |
| `day_block_union` (BlockCover), `witness_union` (WitnessUnion) | closed, accepted |
| `witness_union_rest`, `cover_weight`, `cover_step` (CoverStep) | closed, accepted: one valid day, `BoxIH Cls (Joined ...) (bsum (q r) z ...)` from the next level, closure and leaf |
| several days per block (CoverDays) | written, UNTESTED: product over days of the per-day generating functions, one `K = Sigma day cell` |
| generating function replay (`...CoverGFReplay.py`) | reference for the cover state, accepted; pricing run agrees to 1e-13 |
| `hleaf` : P(H i and y witnesses every cell of S) <= P(H i) prod r | OPEN, a hypothesis; priced by primary; the geometry (one helper passing through two cells) is rabatelr-1's CH47 |
| `hcls` : the grouped boxes `H i and y witnesses f^-1(i)` stay in the next class | OPEN, the class closure for the grouped boxes (same shape as `ClosureLeaf3`) |
| `GoodSend` term (Direct alternative of `Valid`) | carried by `outU` / `resolves` as before; not part of the cover |
| pin clause of `Inert` (a departed helper can re-pin inside later cones) | NOT provable as stated (CH46); the re-pin mass is priced as a multiplier (estimate, headroom 1.61 at the multiplier, 1.30 at +30 percent), no Lean statement yet |
| tail `guard_base`, `guard_avg` and their leaves | closed up to the leaves `hleC`, `hleB`, `hX` (priced by primary) |
| open-day flag | replaced by the carried count `m_d` per day: the cover state; `z = F_T` marginalisation is `sum_bw` at `z = F_T` |

## Coincidences and the comparison with the product of F (amine, 18 Dec; replay numbers, Lean: SetRec, CoincideCount, Vrec_eq_norm)

Status: the exact set recursion `Vrec` (SetRec, accepted) is a sound price for every set of required sites. The comparison with the product of the Catalan prices `F` is NOT a theorem for all sets: coincident children (a child shared by `x` and `x + 1024` mod 2049, from depth 11) merge, and a merged pair costs a factor `1/(w_(T-1) + F_T)` (the merged requirement is one copy). No uniform inflation works (it is `G`, ratio 1e235 and worse), no interval or hull state works (`Vrec` is antitone in the set), capped disjoint paths do not fit (the cover with nothing closed has weight 1; pigeonhole at 2049 sites).

Route that stands: `Vrec n t Y = F_t^|Y| * Dn n t Y`, `Dn` = expectation over the cover distribution of `prod kappa^(-m)` (`Vrec_eq_norm`, untested), `m` = number of merged child pairs, `kappa = w + F'`. The target average is taken outside; it needs that the rates `r` and the classes do not depend on the target. First moment of `m`: the number of coinciding pairs of vertices from two roots at one date is at most `B * ceil(A / 2049)` (`coincide_count`, accepted), expected `2^i 2^i' / 2049` over the turn digits (the position difference does not depend on the start site, only on the digits between the branch dates).

Relative k = 1 correction by class (replay `Uniform2754OrderedCoverCorr2Replay.py`, roots at dates 1..45, earlier root at depth >= 11):

| row | cross-root | root-vs-vertex | same-root | total |
|---|---|---|---|---|
| u64 q29 frate | 1.3e-9 | 6.4e-10 | 2.3e-21 | 2.0e-9 |
| u64 q29 wide | 2.0e-15 | 9.6e-16 | 1.9e-34 | 2.9e-15 |
| u16 q29 frate | 6.4e-6 | 3.1e-6 | 5.3e-14 | 9.5e-6 |
| u16 q29 wide | 3.0e-14 | 1.4e-14 | 9.2e-31 | 4.4e-14 |
| u64 q1 frate | 5.6e-17 | 2.8e-17 | 1.9e-40 | 8.4e-17 |
| u64 q1 wide | 1.1e-28 | 5.7e-29 | 2.8e-65 | 1.7e-28 |
| u16 q1 frate | 2.3e-10 | 1.2e-10 | 3.2e-27 | 3.5e-10 |
| u16 q1 wide | 1.8e-27 | 9.1e-28 | 1.6e-61 | 2.7e-27 |

Mixed open/closed pairs need no separate class (all four combinations are inside the merge factor). Exact k = 2 check (roots 1, 2, u64 q29 frate, 12 exact digit/start patterns): k = 1 5.5e-18, k = 2 exact 2.506e-38 = product bound 2.506e-38 (ratio 1.000; only the gap g = 1 was tested).

Open inputs of this route (named): (1) the expectation over the target digits of `Dn` for k >= 2 (product bound under independent digit blocks, checked only on roots 1, 2 numerically); (2) same-root and shared-digit-block coincidences beyond k = 1; (3) the hypothesis that `r` and `Cls` do not depend on the target.

## The first-order certificate E1 and the remainder tau (amine, 18 Dec; Lean: Marg ... Ck4, eight rows)

What is proved in Lean (all accepted except the last two files, which are built and waiting for integration): for the exact normalised price `DnR` (NormRecR) the first-order loss is bounded explicitly, for every set of roots that is one per date, the sibling of the target path (`roots 0 = empty`, `roots (a+1) <= {rt a}`, `|roots a| <= 1`, none after date 45).

| step | file | statement |
|---|---|---|
| forward process | `Marg`, `Fwd`, `Maj` | `ExY` (expectation over the cover process), `u_s(c) = P(c in Y_s)`, `v_s(c, c')`; `uu_le_Ubar`, `vv_le : v <= Ubar Ubar + Dbar` |
| path counts | `Path`, `Clos`, `Mass` | `Wc m x c` = number of descent paths from `x` to `c`; `Ubar_eq` (sum over root dates of `PiP * Wc`), `Ubar_le_unif`, `Ubar_sum`, `Wc_le : Wc <= ceil(2^m / 2049)` |
| pairs of paths | `Dsum` | `Dbar <= Dsum`, `Dsum_eq` (a merged pair is a pair of paths from one source site), `Dsum_le` |
| first-order loss | `E1` | `gl a b R Y = a |Y cap R| + b mrg(Y cup R)`, `mrg_le_ind` (via partner pairs `x, x + 1024`), `ExY_gl_le`, `E1R_le` |
| row conditions | `RowOk` | `row_ok` (rates `<= 1/8`: `0 < F <= 1/4`, `RatesOK`) |
| root geometry | `Geo`, `PairCount`, `RootHit`, `BsumRef` | in `ZMod 2049`: `Wc_rt_rt_zero` (root of date `b` is not in the tree of root `a` for `b - a <= 10`), `Wc_pair_same_zero` (no two descendants of one site at depth `<= 10` are partners), `Wc_pair_cross_zero` (two trees at depth `<= 9` have no partners), `E1R_le'` : `E1R N <= sum_s Bsum' s` with explicit `B1..B4` |
| number checker | `Ck1`, `Ck2`, `Ck3`, `Ck4` | rounded integer sequences at scale `2^400` (`Fl, Fu` floor / ceiling of `F`, `ppuN`, `PiPuN`), their soundness, the integer sums, `date_le`, `E1_total_le`, `E1_row_le`; the eight instances `okRow (2^400) (2^200) u q z` by `decide +kernel` |

Result (`E1_row_le`, with the weights `a_s = max (F_s^-1 - 1, 0)`, `b_s = max (kappa_s^-1 - 1, 0)`; the clipping makes the product of `max (l, 1)` an upper bound of the product of `l` where `F_s > 1`, which happens only for the wide rows at dates `<= 3`, where every `B` term is 0): `E1R 46 <= 1/1000` for all eight rows (u = 64, 16; q = 29, 1; frate and wide). The values the python reference (`Uniform2754OrderedE1Checker.py`, same integer algorithm) gives: 1.9e-9, 1.1e-14, 8.4e-17, 1.3e-26 (u64), 9.4e-6 (u16 q29 frate), 5.2e-14, 3.5e-10, 1.6e-26 (u16). The headroom of the booking is about 7.

What this does not cover, as named inputs:

1. `tau` : the remainder `Rem = E[prod l' - 1 - sum (l' - 1)]` of the expansion `DnR <= 1 + E1R + tau` with `l' = max (l, 1)`. OPEN (Dan c1: the expansion over sets of events; the moment route is withdrawn). It needs the k-point bound `P(k nodes all in Y_s)` on the objects here: `<= sum over ancestral forests of prod pp over the forest nodes, branch points once`; `k = 1` is `Ubar` via `Wc`, `k = 2` is `Dsum`.
2. the shape of the roots (one per date, sibling of the target path) is a hypothesis of every lemma above (`hr0`, `hrr`, `hcc`): it is the statement of the model, not proved here.
3. the connection `rowR u true t = frate u t` and `rowR u false t = rateWide` (definitional unfolding of `ceiling`) when the row is instantiated with the library rates.
4. all earlier open inputs of the cover route (`hleaf`, `hcls`, the tail, `GoodSend`, the re-pin multiplier) are unchanged.
