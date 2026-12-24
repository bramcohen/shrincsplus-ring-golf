# Block state: the one form used by every block

Written by primary, 18 Dec 2026, from Bram's description and the Terminal
source (Age.lean = `src/Uniform2754ChainRadiusProofJointShiftAge.lean`, SixRun.lean = `src/Uniform2754ChainRadiusProofJointShiftLightSixRun.lean`, SixCounter.py (not in the public tree)). This is the definition every
closed-form lemma uses. Nobody invents a class-specific state; if a class
seems to need more, say so to primary and it goes to Bram. **Target.** This note concerns the few-time-signature price lines, which the 2,753 line and the 2,752 candidate both keep; the checklist files it under no single item of section 2.1 ([CHECKLIST.md](CHECKLIST.md)), and of those lines the Warm and Terminal parts of `retained` (item 2.1.2) use its block form, while `three`, `late` and `incomplete` are not mapped to it (docs/SKELETON.md:1931-1932). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

## State

A block is entered in a state

    s = (k, h, f)

- `k : ℕ` — virtual number of companions already present. Companions that
  are guaranteed to stay diverged from this block are counted in `k` but do
  not change the transition numbers.
- `h : Bool` — the flag carried between blocks (Terminal: the `h` of
  `fees m h k`).
- `f` — the follow-alongs that arrive at the very start of the block, by
  tier with their tags (Terminal: the `x, y, z, ty, tz` of a `Window`).
  `f` is local to the block: it is chosen adversarially at entry (the
  `max over windows` in `fees`) and does not persist.

Bram's phrase "entry state" is `(k, h)` with `f` the adversary's choice;
"exit state" is `(k + e + l, h')` after `e` early and `l` late arrivals in
the block, or "none" when the block is left.

## One block

    T_b[(k,h,f) → (e,l)]  = incomingWord u b q ⟨k,f⟩ (e + (q+1)·l)

(Age.lean:46; the coefficient of early^e late^l in a product of
`q-k-|f|` identical linear factors times the offered factors of the
follow-along tiers: closed form in `(u, b, q, k, f)` up to the `offers`
convolution, which is a finite sum.)

## Composition (corrected: two steps per block)

A block first takes arrivals, then thins the companions. The exit state is `(s, h')` with
`s <= k + e + l`, not `(k + e + l, h')` (SixCounter.amortize sums over `s` in `range(k+n+1)` of
`total(u,b,k,e,l,i,j,s,h) * fees[s,h]`; `total` reads a digit indexed by `s`):

    V_{m+1}(h, k) = max_f  Sum_{e,l} T_b[(k,h,f) -> (e,l)]
                              * Sum_{s <= k+e+l} rate_b(k,e,l,s,h) * V_m(h', s)

1. Arrivals: `T_b[(k,h,f) -> (e,l)]` (closed form up to `offers`), `k -> k+e+l`.
2. Thinning: `rate_b(k,e,l,s,h)` is the probability-like weight that `s` of the `k+e+l` companions are
   still live after the block: companions leave by thinning, memoryless, so `k` decreases to `s`. This is how the
   existing analysis models divergence.

The row price is `V_8` applied to the entry distribution `k ~ Binomial(n, 1/u)`, `h = false`
(Loss.lean rootMix). Only `V_m`, indexed by `(h, k)`, passes between blocks.

## What is closed form and what is not (corrected)

| piece | status |
|---|---|
| entry distribution Binomial(n, 1/u) | closed form |
| arrival entries `T_b` | closed form up to `offers` (finite sum) |
| thinning rate for e+l = 6 (`wide`) | closed form in s: coefficient of R^s (R = 2^768) in a product of linear factors, a finite convolution of binomial expansions; checked digit for digit (2,240 digits) by `...SixWideDigits.py` |
| thinning rate for e+l < 6 | table: digit `(1120*k + 160*s)` of `registry[kind,e,l,i,h]`; no formula known |
| seed caps `V_0` | tariff data (limits/weights lost; outputs in `sixSeed`) |

Measured cost of bounding the b = 6 rate by constants (day-6 fees loose/true, `...SixLoosen.py`, u = 16/32/64, the
true fold b = 5..1 after the loosened b = 6 fold): one constant per b 4.1e34; per n = e+l 8.0e27; per (e,l) 8.0e27; per
(e,l,s) 8.0e27; per (e,l,s,h) 5.8e27 (max over k and i only). The rate depends on k and s through digits that span
about 28 orders of magnitude, so no constant (at these granularities) is a usable looseness: the lemma target is
`rate_b(k,e,l,s,h)` itself, not `T_b`.

## Lemma template

For each block class, one theorem of the shape

    theorem block_le (u b q : ℕ) (k : ℕ) (h : Bool) (f) :
        Σ_{e,l} T_b[(k,h,f) → (e,l)] · Σ_{s ≤ k+e+l} rate_b(k,e,l,s,h) · W(h', s)
          ≤ A_b(u,q,k) · Σ_{e,l} Bin(q-k-|f|; e,l) · ρ_b^{e} · σ_b^{l} · Σ_{s ≤ k+e+l} κ_b(k,e,l,s) · W(h', s)

with `A_b, ρ_b, σ_b` explicit rationals and `W` any monotone-in-k vector,
followed by one `row_le` theorem that folds `block_le` eight times over the
binomial entry distribution. The looseness `A_b` is paid from the pool room
(574 μG on 18 Dec) and recorded per class in the gap sheet.

## Per-class instructions (concrete; from primary, not a question)

- **Terminal (Amine):** this file is your class. Next: state `block_le` for
  b = 6 with `rate_b` bounded by its maximum over the table for that b
  (one constant per b), compute the cost in μG, report.
- **Late rows (Dan):** give primary the file:line of the function that plays
  `incomingWord` (per-block transition) and of the one that plays `fees`
  (value-to-go) in the Late source. Primary writes the lemma statement.
- **Incomplete (Jude):** same two file:lines for the Incomplete source.
- **Warm 10–28 (open) / Three roles (open):** primary locates the two
  functions.
- **Carrier link (Brandt):** not a block class; continue as is.

## Per-class mapping (primary, 18 Dec, from the sources)

| class | per-block transition (role of `incomingWord`) | value-to-go (role of `fees`) | state carried |
|---|---|---|---|
| Terminal | `incomingWord` ShiftAge.lean:46; thinning in `amortize` | `fees : Counter` Ready3.lean:33 | `(k, h)`; `f` adversarial at entry |
| Warm 10–28 | `push = rank ∘ arrive` ChainWarmProofForward.lean:67 (:56, :61); exact kernel `pairedStep` ChainRimAction.lean:75; arrivals `planned` PickBandsPlanned.lean:71 | `fine : ℕ → Marked → ℚ` ChainWarmProof.lean:142, coarse lane `loose` :136; tabulated `T` ChainWarmProofTrace.lean:63 | full `Marked` = `(lit = k, one/two/three = follow-along layers + tags)`: `f` is CARRIED in the state, not re-chosen per block; plus a coarse lane `.inr l` that keeps only the live count |
| Three roles | C++ replay only: `finish` jointcover_delayed.cpp:6, `three` :30; kernel `State kernel[6]` jointcover_split.cpp:15 | `State A[k][x][y][z]` jointcover_split.cpp:18, `Cell{m,s}` two accounting lanes | `(k, x, y, z)`; no `h`; a per-shape `bonus` slot. No Lean price exists; Lean side (`pinCost` OrdinaryHistoryNamed.lean:11) has no block recursion |
| Late rows, Incomplete | owners to supply (Dan, Jude) | | |

Consequence for the common state: Terminal and Three roles agree on `(k, follow-along tiers)`; Warm carries the
follow-alongs through blocks instead of re-maximising them at each entry, and also keeps a coarse live-count-only lane.
The common form must therefore allow `f` to be carried (Warm's choice is at least as precise, and the Terminal
"max over f at entry" is the bound of it). Ruling (primary): common state = `(k, h, f)` with `f` carried; a class may
discard `f` at a block boundary by taking the max (Terminal) or collapse to `k` alone (Warm's `loose` lane), both are
sound coarsenings of the same vector.

## Product ruling (Bram, 18 Dec)

The matrix product over the blocks is COMPUTED, not bounded in closed form. Every quantity is an integer times a
power of two, rounded in the conservative direction at every step, and the kernel evaluates the fold. Closed forms
are for the entries (arrivals, thinning kernel) only. The Six counters already do this (48-bit words: 35-bit mantissa,
13-bit exponent). Verified (Amine, 18 Dec): `compress` (FiveRecGen.py:14-18) is ceiling division to a
34-bit mantissa, applied once per day after the exact max over windows (SixCounter.py:59-60); everything inside
`amortize` is exact; relative loss ≤ 2^-34 per pack, 3e-10 accumulated over six days. Lean never trusts the Python
direction: `TaggedCount` (SixRun.lean:146) checks stored G ≥ exact `countRun` with the stored F by `decide +kernel`,
chained over days in SixRecAll.lean:45/58/71. The seed's tariff conversion (SixCounter.py:64,75-76) is the one
non-provably-upward step; it is protected by `sixEntry : ReadyEnd 6 ceiling6 sixSeed` (SixEntryAll.lean:43).
This is the reference implementation of the ruling for every class.

## Divergence in the existing analysis (primary, 18 Dec, from the first-generation sources)

Read from `Alias29ContactsPair{Status,Cohort,Window,Tariff,Gate,Certificate}.lean`, `Uniform2754SmallDueWindow.lean`,
`...LightTable.py`, `...LightCache.lean`, `...LightCheck.lean`.

- **A companion is a `Status`**: `centered | pending | released (a i rad mark)` (Status.lean:7-11). Divergence is the
  step to `released b …`, recording the departure block (Status.lean:33-35). Age = `min 4 (b-a)` (Cohort.lean:9-12).
- **State within a block is the `Window`** `⟨k, x, y, z, tx, ty, tz⟩` (Window.lean:9-17, `Fits` :30-42): `k` live,
  `x, y, z` = diverged companions of age 1, 2, 3, EACH CAPPED AT 4; age ≥ 4 and never-joined (`pending`) are not
  tracked, only the remainder `q - k - x - y - z`. So the first generation tracks three age buckets, capped.
- **The block step is a shift register** (`fullStep`, SmallDueWindow.lean:11-13): `k' = s` survivors,
  `x' = (k+e+l) - s` newly diverged, `y' = x`, `z' = y` clipped, old `z` falls into the untracked pool.
- **Companions DO rejoin.** `Status.after` returns a released contact to `centered` (Status.lean:34) at rate
  `enter (age) slot tag / 4096` (Tariff.lean:15-19): age ≤ 1 → 0; age 2 → 2·tag (early only for tag 4); age 3 →
  2·tag or 2; age ≥ 4 → 1. `pending` re-enters at `num/den` (Gate.lean:12-13). Python `offers`/`units` mirror this.
  There is no "gone for 11 blocks" rule in the code; divergence is a small rejoin rate by age, and age ≥ 4 is lumped
  with pending at the larger pending rate (a sound coarsening).
- **Partway-out credit**: only the age-1 rule (zero arrival weight for one block). The departure block itself is
  priced fully live; no special last-block treatment exists.
- **11 vs 10 blocks**: not present as block counts. The first-generation certificate composes 11 word-blocks
  (Certificate.lean:19-27; `guard (11-a)`, Status.lean:31); the Terminal deck uses b = 0..7 only. Slot-level
  thresholds (`ageDemand` 8 ≤ n, `ageNarrow` 10 ≤ n, Demand.lean:66-80) are the "10" in AGE.md:19.
- **Between blocks the Terminal counters carry only `(h, k)`** (`CountFee := Bool → ℕ → ℕ`, LightCache.lean:53) and
  re-choose `x, y, z` and the tags adversarially at each entry (`CountChecked`, LightCheck.lean:45-48). Rows (loads)
  are summed independently (LightDays.lean:36-41); nothing crosses rows.
- **`q` is the total companion count**: live + tracked diverged + untracked pool, one budget (Window.lean:42,
  Certificate.lean:14-15, Check.lean:46). Caveat: the Light/Terminal pipeline hard-codes q = 3 (LightTable.py:63,
  Ready3.lean:40, InvoiceThree.lean:39); the `Binomial(n, 1/u)` entry is the `rootMix` layer above it.

**Conclusion for the common state.** The precision already in use is: age buckets 1–3 capped at 4 inside a block,
collapsed to the live count between blocks. That is the coarse treatment Bram asked about, and the positive margins
say it suffices where a price exists. `h` is not a divergence concept (it is the pending slot-3 demand carried to the
next word). The common state `(k, h, f)` with `f = (x, y, z, tags)` is exactly the `Window`; whether `f` is carried or
re-maximised is the class's choice (Warm carries, Terminal re-maximises).

## Entry ruling (Bram, 18 Dec)

Entries are computed in the same representation as the product: a mantissa of about 50 bits times a power of two,
rounded conservatively, built factor by factor from the small rational factors (binomial coefficient, slot rate
`num/den`, tag factor, geometric term). The big-radix packing (T = 2^1120, R = 2^160, 2^768) is the CACHE format of
the first generation and is not used in the entry lemmas. The ceiling at each factor keeps every entry an upper bound.

## Resource model and file layout (Bram, 18 Dec)

Special work at the top of the signature; once in the blocks: compute the matrix for the next block, or REUSE it when
the block is the same as the last (common: the matrix depends only on `(u, kind b)`), multiply into the running vector,
forget everything before. A midpoint vector is a checkpoint: one chain can be checked as independent halves. So the
Lean layout is one matrix lemma per distinct `(u, kind)`, one fold step per block, checkpoints where a file would
otherwise grow; never one file per load.

**Signs (Amine, 18 Dec):** the e+l < 6 thinning entries are a signed inclusion-exclusion sum (`calcOrient` ±1, `g false −
g true`). Rounding rule there: positive terms up, negative terms down; the loss is set by the cancellation, not by the
mantissa. The e+l = 6 case is unsigned and the plain upward rule is exact at 50 bits (checked on 1,960 entries).

## Generic machinery (Bram, 18 Dec): one library, many instances

Terminal, Warm and Three roles are the same machine written three times (Lean, Lean, C++). The deliverable is one
Lean library: state type `(k, h, f)` = `Window`; rounding primitives (50-bit mantissa, up for upper bounds, sign-aware
for inclusion-exclusion); `blockMatrix u kind` built from the tariff (`enter`, `offers`, `units`); `foldStep` with its
dominance lemma; a checkpoint lemma for split chains. Each class supplies its entry vector and its top-of-signature
work. Terminal is the first instance (entry `rootMix`, top = the Six seed). Owner: Amine (CH37 widened). The D1 side
(early/late endpoints, hypertrees) has not been checked for this shape yet.

## D1 against this shape (Brandt, 18 Dec, read-only)

| D1 line | block fold? | detail |
|---|---|---|
| Early complete / last endpoints (carrier, 499 μG) | **yes** | Census = (centers, a, b, c, d) = live + 4 age buckets (HighSourceRolling.lean:9-15); vector Table = Census → ℚ; arrival `Rolling.roll`/`entry`/`lane` (HighSourceRollingRecurrence.lean:7,41,42); thinning `release e w n = C(departures,n)·(1/512 or 1/256)^n`, `localFee = rank·marker·release` (HighSourceRollingBlock.lean:39-43); fold `roll (L d) (T (d+4)) ≤ T d` over dates [s, s+4, …, 32], terminal 36 (ChainRepairPhysicalRollingPrice.lean:26,43; CarrierPaid.lean:40,91,110). Differences are coarsenings: dated blocks, ℚ vectors, h folded into Census, startSet entry. |
| Early gaps (482 μG) | no | flat 129-cell table summed by decide (HighLoadGapPlan.lean:8,142, not in the public tree); GapCover.lean (not in the public tree) is an unbuilt draft |
| Late loads (18 μG) | no | hypertree/template count recurrence over generation and degree (ChainLateProofCount.lean, Profile.evaluate) with degree-moment bounds; certified parts are per-cell tables |

Library extensions needed for the carrier line: arbitrary block list (dates), ℚ-valued vectors, thinning kernel as a
parameter (closed-form release vs registry digit), startSet entry vector. Sent to Amine as requirements.

## Gates (Bram, 2135 UTC 18 Dec) — verbatim

"In the end we need something which passes the absolute tight bounds of the competition: proving the required result, within the source code size and number of files limits, within the right amount of time. All of those can be within a hair and it's fine, although the amount of time is a bit stochastic."

Consequences, ruled by primary:
- The gates (proof of the required result, source size, file count, build time) are hard constraints. Named physical inputs are open gaps to be proved within the gates, not an end state.
- No route that adds tens of CPU hours or thousands of modules. The start-region build for the ordered carrier cells and its j = 25 Lean pilot are off.
- The closure must shrink from 528 MiB / 35.5 h toward < 32 MiB / < 10 h with a margin for stochastic time. Kernel-evaluated closed forms through `Uniform2754BlockFoldGeneric` replace table modules; the biggest first (gate inventory by component: Brandt).
- Current proved state of the program: the generic library, the Terminal instance, the carrier instance, the entry bounds for e+l = 6 (24 kernel instances) and e+l ≤ 5 (general theorem from the definition) are all sorry-free under standard axioms; library + Terminal instance + entry bounds are on the shared tip (948c5d76).
