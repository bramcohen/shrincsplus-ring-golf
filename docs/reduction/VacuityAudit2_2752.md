# Vacuity audit: retain account bridge and reader path estimates at 2,752

Audit against `main` at `3005305923717127fad06a3d5d96eda02e3c8f8d`. Each
audited declaration is checked for:

1. **Joint satisfiability of hypotheses** (no `False`-producing premise, no
   mutually inconsistent binders, no empty quantification or summation domain),
   with an explicit concrete instance;
2. **Non-triviality of conclusion** (strictly positive or non-tautological on
   concrete witnesses, not a degenerate `0 ≤ 0` or `0 = 0`);
3. **Downstream fit** (whether the proved conclusion and its unfolded
   definitions match the exact type and mathematical quantity required by
   downstream consumers on the 2,752 security route, and which open premises a
   later module must still supply).

## Summary verdict

| # | Declaration | File and commit | Verdict |
|---|---|---|---|
| 1 | `Retain2752.zRow_le_groupedRow` | `src/Uniform2752RetainComplete.lean` (`bramcohen/w8-retain-account`, `bd8410d0daccbb70c74ab4401e3d9e48ff8ab9eb`) | **PASS** |
| 2a | `Seed.installedPath2752` | `src/ReaderPath2752.lean` (`opus-h1-readerpath`, `4a8160702050cd00097626986c4457e627131127`) | **PASS** |
| 2b | `Seed.installedPath2752_gates` | `src/ReaderGrid2752.lean` (`opus-h1-readergrid`, `dd13664e827228aa68819dcecfe0e76af7ce3844`) | **PASS** |

---

## 1. Installed retain account to grouped polynomial (`bd8410d0daccbb70c74ab4401e3d9e48ff8ab9eb`)

`zRow_le_groupedRow` lives in `src/Uniform2752RetainComplete.lean:9` (branch
`bramcohen/w8-retain-account`) in namespace
`Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752`.

```lean
theorem zRow_le_groupedRow (t : Fin 28) (lo : 3 ≤ t.val+1) :
    zRow t ≤ groupedRow t :=
  joint_of_cells t lo (fun k d => jointCellBound k (t.val+1) d)
```

* **Hypotheses and joint satisfiability.**
  * There is one index parameter `t : Fin 28` and one propositional guard
    `lo : 3 ≤ t.val + 1`, jointly satisfied by all 26 active loads
    `t ∈ {⟨2, _⟩, ⟨3, _⟩, …, ⟨27, _⟩}` (`q = t.val + 1 ∈ {3, …, 28}`).
  * Every intermediate proof obligation along the reduction chain is discharged
    unconditionally inside the proof:
    * `CellBound (t.val + 1) d (jointTable k (t.val + 1) d)` is proved for all
      `k : Fin 3`, `d : Fin 4` by `jointCellBound`
      (`src/Uniform2752RetainCellPrice.lean:154`);
    * all 59,160 radix-`2^72` single-bonus deletion inequalities
      (`∀ n ≤ 28, Delete.check n = true`) are discharged by `Delete.checked_all`
      (`src/Uniform2752RetainDeleteAll.lean`);
    * `Accounts (Event.width k) (t.val + 1) A D` at unit `2^500` is supplied by
      `ledger allRanks HistU16B8N1.checked (0 < 2^500) (Event.width k) (t.val + 1) (by omega)`;
    * the unit free-scan rates `current (Event.width k) 7 = 1` and
      `current (Event.width k) 8 = 1` across `k : Fin 3` are discharged by
      `fin_cases k <;> decide +kernel` (`src/Uniform2752RetainBridge.lean:254–255`).

* **Audit of unfolded definitions (`zRow` and `groupedRow`).**
  * **Left-hand side (`Tight.Bulk.Joint2752.zRow`, `src/Uniform2752RetainJointDefs.lean:41`).**
    ```lean
    def jointTable : Cohorts.Offset.Tables :=
      fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d

    def zRow (t : Fin 28) : ℚ :=
      (∑ k : Fin 3, Load.commonPrice k t *
        accountRate (lanes shelf (2^500)) (finalLane HistU16B8N1.catalogue (2^500))
          jointTable k t) * 10^6
    ```
    * `jointTable` is definitionally equal (`rfl`) to the table argument
      `fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d`
      of `Tight.Bulk.retain_natural` (`src/Uniform2752LocalFourM1.lean:93`) and
      `Tight.Bulk.actualFour_total` (`src/Uniform2752LocalFourNatural.lean:72`).
    * Unfolding `directPrice` (`src/Uniform2754ChainRimWarmSweep.lean:133`) and
      `tableCost` gives the exact identity
      `directPrice (2^500) jointTable = ∑ t : Fin 28, zRow t`
      (verified in `directOfRows`, `src/Uniform2752RetainJointDefs.lean:94`).
      At `t = 0, 1` (`t.val + 1 ≤ 2`), `accountRate`
      (`src/Uniform2754ChainRimOffsetAction.lean:249`) takes its `if`-branch `0`,
      so `zRow 0 = zRow 1 = 0`; `lo : 3 ≤ t.val + 1` covers all 26 nonzero rows.
    * For `3 ≤ q = t.val + 1 ≤ 28`, `accountRate` sums over `d : Fin 4` with
      weight `Load.unitCap k` (`src/Alias29HeavySum.lean:7`), takes
      `rootMix (Event.width k) q` (`src/Uniform2754OrdinaryHistoryProbePickBandsWell.lean:136`)
      over initial lit counts `i ∈ range (q + 1)` (`0` at `i = 0`, initial state
      `⟨⟨i, 0, 0, 0⟩, 0, 0, 0⟩` for `1 ≤ i ≤ q`), runs 7 transitions of `sweep`
      (`b = 0, …, 6`, mask `∅`, activation cutoff `26`), and at `p = 0` evaluates
      `pooled (Event.width k) 26 q d A D s (jointTable k q d)` (step 7 over
      `m ∈ first d`, step 8 via `close` / `lastStep` over all 16 masks `v : Mask`,
      and `max 0 (Temperature.menuCost sharedRaw.expand q d (s.base.lit + n) m v (Adjusted.terminal …))`).
  * **Right-hand side (`Retain2752.groupedRow`, `src/Uniform2752RetainStructure.lean:87`).**
    * `groupedRow t` uses the exact same outer `* 10^6` factor, width sum
      `k : Fin 3`, `Load.commonPrice k t`, mask lead-bit sum `d : Fin 4`,
      `Load.unitCap k`, `rootMix (Event.width k) q` (`i = 0 ↦ 0`), books
      `A = lanes shelf (2^500) (Event.width k)` and
      `D = finalLane HistU16B8N1.catalogue (2^500)`, and 7 initial
      `ChainRim.pairedStep` transitions (`prefixPrice`, `b = 0, …, 6`, cutoff `26`).
    * At the terminal step `p = 0` on `Sound s q` states, `groupedRow` evaluates
      `grouped q d A D s` (`src/Uniform2752RetainStructure.lean:67`):
      * Every finite summation domain is non-empty: `Bands.first d` has size
        `8, 4, 2, 1` for `d = 0, 1, 2, 3`; `range (N + 1)` (`N = q - k - i`),
        `range (r + 1)`, `range (i + 1)`, `range (r - n + a + 1)`,
        `range (k + n + 1)` and `range (j + b + 1)` in `bill`,
        `(univ : Finset Mask)` (size `16`), `{.short, .early, .late}` (size `3`),
        `range (K - j + 1)`, and `range (q + 1)` in `response` all have size `≥ 1`.
      * `picks N g m r` (`src/Uniform2752RetainPicks.lean:11`) is proved in
        `formula` (`src/Uniform2752RetainDigits.lean:45`) to equal the exact
        degree-`r` coefficient of `(1 + 4X)^z (1 + 2X)^(y - z) (1 + X)^(N - y)`
        with `y = min N g`, `z = min y m`.
      * In `bill` (`src/Uniform2752RetainStructure.lean:56`), the guard
        `n < 26 ∧ b < 26` matches the `pairedStep` and `lastStep` cutoffs (`k = 26`),
        and `c ∈ range (j + b + 1)` matches `(s.step j n t r tag).base.lit + b = j + b`.
      * In `response` (`src/Uniform2752RetainStructure.lean:25`), on every
        reachable cell (`j ≤ K = k + n`, `c ≤ h = j + b`, `K + b + p ≤ q`,
        `s ≤ K - j`, `a ≤ i` with `l = i - a`), none of the natural subtractions
        underflow prematurely: `h - c = ctx.dark - (ctx.common + ctx.extra)`,
        `q - c - (p + s) = ctx.dark - (p + s)`,
        `K + b - c + l - s = ctx.recent - hit - s` (`hit = (s.base.one - u) - l`),
        and `limit = if h ≤ 5 then h else min q (blockLimit h) = cell.limit`
        (`src/Uniform2752RetainCellPrice.lean:77–91`, `135–145`).
      * The assignment rate divisor `2048^p` (`p = r - n + a - b`) is factored
        once out of `Assignment.Block.u = u / 2048` (`select_block`,
        `src/Uniform2752RetainSelection.lean:169`) into `/ 2048^(r - n + a - b)`
        in `grouped`, while `p.factorial * (K - j).descFactorial s` remains inside
        `response`, matching `Temperature.cost` with neither omission nor
        double-division.

* **Concrete instance and non-triviality.**
  Take `t = ⟨2, by decide⟩` (`q = 3`, `lo : 3 ≤ 3`) or `t = ⟨6, by decide⟩`
  (`q = 7`, `lo : 3 ≤ 7`).
  * `Load.commonPrice 0 t = npos 0 * (bank 0).getD q 0 / 2^200 > 0`
    (`src/Alias29Normalize.lean:24`, `src/Alias29Pooled.lean:7`:
    `(bank 0)[3] = 12220050269065126491686867638911358728545865455019780734976 > 0`,
    `(bank 0)[7] = 145061817511170494814050677409909007130409401868102985056256 > 0`),
    and `Load.unitCap 0 > 0`.
  * Every transition weight in `zRow t` is nonnegative (`Accounts.safe`,
    `Accounts.last`, `max 0 _ ≥ 0`), and on active initial counts `1 ≤ i ≤ q`
    the joint menu polynomial `sharedRaw.expand` has strictly positive terminal
    mass (`zRow t > 0` at every `q = 3..28`, summing to `≈ 918.183 µG` across
    the 26 active loads, [RetainDelta2752](RetainDelta2752.md)). Hence
    `0 < zRow t ≤ groupedRow t` is strictly non-trivial on all 26 active loads.

* **Downstream fit.**
  * `groupedRow` in `src/Uniform2752RetainStructure.lean` is the exact
    declaration bounded on the left of
    `Retain2752.groupedRow_le (t : Fin 28) (lo : 3 ≤ t.val+1) : groupedRow t ≤ contractedRow t`
    (`src/Uniform2752RetainContract.lean:172`). Chaining the two theorems yields
    `zRow t ≤ contractedRow t` for all `3 ≤ t.val + 1` with **zero open hypotheses**.
  * Once deliverable **Z** ([LeanRemaining2752](LeanRemaining2752.md)) supplies
    the 26 rational/integer row bounds `contractedRow t ≤ zCapNew t`
    (`∑ zCapNew ≤ 1029945644 / 10^6`, replacing the old uncontracted
    `918182972 / 10^6` `zCap` table in `src/Uniform2752RetainJointDefs.lean`),
    summing over `t : Fin 28` discharges
    `directPrice (2^500) jointTable ≤ 1029945644 / 10^6` for
    `Tight.Bulk.retain_natural` (`F = 1136 ≤ 1432` in `hM1_of_fold`).

---

## 2. Reader path estimates in sum form (`4a8160702050` and `dd13664e8272`)

Both theorems live in namespace
`Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed` and target deliverable
**R10** ([LeanRemaining2752](LeanRemaining2752.md),
[ReaderPath2752 (1)](ReaderPath2752.md), [ReaderGuards2752 §§3–4](ReaderGuards2752.md))
on the replicated exterior space `Ω₀ × Fin (2^128) × Fin (2^128)` (`W = |Ω₀| · 2^256`).

### 2a. `installedPath2752` (`src/ReaderPath2752.lean:80`, `4a8160702050cd00097626986c4457e627131127`)

```lean
theorem installedPath2752 {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ) (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (hh : {ω // Us ω} → Fin (2^128) → Fin (2^128) → Hash)
    (pp : {ω // Us ω} → Service sz (K × Coord)) (tt : {ω // Us ω} → Raw sz Bool)
    (xx : {ω // Us ω} → K × Coord → Label)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (InputEvent : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (coupled : ∀ (ω : {ω // Us ω}) a s,
      Coupled pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (InputEvent ω a s) N)
    (split : ∀ (ω : {ω // Us ω}) a s, SignSplitKG pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω)
      (fun _ => 1) (Keep ω.1 a s) (InputEvent ω a s) (I ω.1 a s) False N)
    (descent : ∀ (ω : {ω // Us ω}) a s, DescentK pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω)
      (fun _ => 1) (Keep ω.1 a s) (InputEvent ω a s) (IGen (key a s) (pp ω) (tt ω) (xx ω) N) False
      (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s) P [] y N)
    (cnt : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, InputEvent ω a s i) ≤ D0 ω.1 a s + M ω.1 a s + A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω}, (J (states (xx ω) (pp ω) (tt ω) N) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ T ω a s)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hIb : ∀ ω, (∑ a, ∑ s, ind (I ω a s)) ≤ ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hLb : ∀ ω, (∑ a, ∑ s, ind (L ω a s)) ≤
      ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2)
```

#### Complete hypothesis inventory for `installedPath2752` (20 propositional hypotheses + `[Fintype Ω₀]`)

| # | Hypothesis / instance | Role | Status in `ReaderGrid2752` (`dd13664e82`) | Later deliverable that must supply it |
|---|---|---|---|---|
| 0 | `[Fintype Ω₀]` | Finite exterior copy space (`W = \|Ω₀\| · 2^256`) | Retained (must satisfy `0 < Fintype.card Ω₀` to divide by `W`) | **R8 / R10** (replicated exterior of [ReaderGuards2752 §2](ReaderGuards2752.md)) |
| 1 | `x1` | `∀ ω a s, X ω a s ≤ 1` (unusable-copy bound in `usable_split`) | Retained | **R8** (`X` is a `[0, 1]` retained-win indicator) |
| 2 | `hX` | `∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s)` | Retained | **R8 / R10** (`le_rfl` when `X = ind Keep` on `Us`) |
| 3 | `coupled` | `Coupled pg (key a s) (hh ω a s) (pp ω) (tt ω) (xx ω) (InputEvent ω a s) N` on `Us` | **Discharged** by `coupled_grid` from `G`, `hΔ`, `hk` | Discharged in 2b (reduces to **R7** gate `G`) |
| 4 | `split` | `SignSplitKG … (Keep ω.1 a s) (InputEvent ω a s) (I ω.1 a s) False N` on `Us` | **Discharged** by `signSplitKG_mono` + `signSplitKG_launch` from `lastWriter`, `fits`, `hIL` | Discharged in 2b (reduces to **R9** sign inputs) |
| 5 | `descent` | `DescentK … (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s) P [] y N` on `Us` | **Discharged** by `descentK_reader` from `so`, `signal` | Discharged in 2b (reduces to **R9** verification inputs) |
| 6 | `cnt` | `ind (∃ i < N, InputEvent ω a s i) ≤ D0 + M + A` on `Us` | **Discharged** by `cnt_four` from `hD0`, `hM`, `hA` | Discharged in 2b (reduces to **R10** hit counts) |
| 7 | `hJ` | `(J (states (xx ω) (pp ω) (tt ω) N) : ℚ) ≤ Jx ω.1` on `Us` | Retained (at `pp = gridService Δω dω`) | **R10** (`Jx` defined as `J (states …)` on `Us`, `0` off `Us`) |
| 8–12 | `d0, m0, a0, z0, j0` | Pointwise nonnegativity of `D0, M, A, Z, Jx` on all `Ω₀` | Retained | **R10** (step sums of indicators on `Us`, `0` off `Us`) |
| 13 | `eD` | `∑ D0 ≤ ∑ H0` (deep and quarter live-fee comparison) | Retained | **R10** ([ReaderPath2752 §3](ReaderPath2752.md) deep/quarter fibre average) |
| 14 | `eM` | `∑ M ≤ readerGamma * ∑ Z` (middle live-test comparison) | Retained | **R10** ([ReaderPath2752 §3](ReaderPath2752.md) 24-rival conditional average) |
| 15 | `eA` | `∑ A ≤ ∑ Hu` (upper input-fee comparison) | Retained | **R10** ([ReaderPath2752 §3](ReaderPath2752.md) chain and evaluation-fibre average) |
| 16 | `budget` | `floorQ * Jx + H0 + readerGamma' * Z + Hu + floorQ * star ≤ T` pointwise | Retained | **R10** (`actionTable2752` + `seed P` `fee_sum` on `Us`, `0 ≤ 0` off `Us`) |
| 17 | `hε` | `(Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀` | Retained | **R8 / R10** (with `ε ≤ 2^-160` from **R3** `law_of_facts` + source marginal) |
| 18 | `hIb` | Per-`ω` bound `∑_{a,s} ind I ≤ 2^256 / 2^1500 + 119808 · floorQ · ∑_{a,s} Kc` | Retained | **R9** (`NonceRisk §1` / `LaunchPrice §3.3` on deleted `V_p` blocks) |
| 19 | `hKb` | Per-`ω` bound `119808 · ∑ Kc ≤ ∑ star + 119808 · ∑ M + 3115008 · 2^40 · 2^256 · ind (¬ Us ω)` | Retained | **R9** (`LaunchPrice §§3.4, 4.1–4.2` marker transfer + `26 · 2^40` cap) |
| 20 | `hLb` | Per-`ω` bound `∑_{a,s} ind L ≤ 2^256 · (6 · N · floorQ^2)` | Retained | **R9** (`PlayerResidual2752 §5` / `ReaderPath2752 §4` linked-output bound) |

---

### 2b. `installedPath2752_gates` (`src/ReaderGrid2752.lean:150`, `dd13664e827228aa68819dcecfe0e76af7ce3844`)

`installedPath2752_gates` instantiates `hh := gridDest Δω dω tω xω G`,
`pp := gridService Δω dω`, `tt := tω`, `xx := xω`, and
`InputEvent := gridIE Δω dω tω xω G`, discharging `coupled`, `split`, `descent`,
and `cnt` of `installedPath2752`.

#### Complete inventory of hypotheses in `installedPath2752_gates` and what later modules must still supply

`installedPath2752_gates` has **26 explicit propositional hypotheses**, `[Fintype Ω₀]`,
and the structured four-family gate witness
`G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V` (whose
definition in `src/ReaderGateOff2752.lean:175`, commit `1c82c9864b`, packages
18 proof obligations per `(ω, a, s)`). Every obligation that remains for later
modules is listed below by group:

1. **Population and win link (still to be supplied by R8 / R10, with R3 and C):**
   * `[Fintype Ω₀]` (with `0 < Fintype.card Ω₀` so R11 can divide by
     `W = (Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)`), `Us : Ω₀ → Prop`, `ε : ℚ`,
     and `hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀`;
   * `x1 : ∀ ω a s, X ω a s ≤ 1` and
     `hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s)`.
     In R8/R11, `X` must also satisfy the destination comparison
     `win(a, Q) ≤ f + β · E_inst X` (via `Completeness` **C** and
     `idealEqTrial` / `transferAtKey`), and `ε ≤ 1 / 2^160` (via **R3**
     `law_of_facts` and the source marginal).

2. **Four-family gate on usable exteriors (still to be supplied by R7):**
   * Shared per-exterior data `Δω : {ω // Us ω} → Deep sz K`,
     `dω : {ω // Us ω} → Tp N`, `tω : {ω // Us ω} → Raw sz Bool`,
     `xω : {ω // Us ω} → K × Coord → Label`, and per-pair gate
     `G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V`;
   * Alignment hypotheses `hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω` and
     `hk : ∀ ω a s, (G ω a s).sk = key a s`;
   * All 18 proof fields inside each `G ω a s : ReaderGateOff sz K V`:
     * domain and record invariants: `allSites : AllSites Δ`, `vs : VarSel M`,
       `fi : FixedIn M`, `vo : ValOut M`, `un : UniqueM M`, `pl : PhysLive U`;
     * rule and packet-shape disjointness: `ho : Δ.other = gateOther fams4 bg`,
       `hb : Δ.bg = bg`, `rs : RecShape R`, `us : UpShape U`;
     * conclusion-transfer and placement on model table `T₀` and pre-exchange
       table `T`: `hN : ∀ q ∉ N0 Δ (N1 fams4), T q = T₀ q`,
       `hD` (non-out, non-seed deep placement at `Δ.U l`),
       `hQ` (decoded prescribed quarter lookup),
       `cw` (decoded matching middle candidate lookup),
       `hR` (prescribed recorded lookup),
       `hU` (prescribed upper lookup),
       `hT` (ungated, non-deep, non-`Inst` queries equal `bg`), and
       `hI : ∀ q, Inst q → Gen sk q`.
     * *(Note on stacked branch `opus-h1-middlegate`, `796f0614cd`:
       `ReaderMiddleGate2752.deleted_T0` and `physMid_hit` already prove that
       deleted middle rings `M.kind r = .none` leave `gateAt` into `bg` and lose
       no `HitMid` event.)*

3. **Sign branch on usable exteriors (still to be supplied by R9):**
   * `lastWriter`: on `Keep`, `¬ IGen`, `¬ ∃ j < N, gridIE … j`, an agreed prefix
     `real … i = Run … i` at `i < N` with `IsSign … i` and `Active ω a s i` has
     `¬ Diff …` (active sign issues the identical signature bytes on the merged
     grant);
   * `fits`: under `Keep`, `¬ IGen`, `¬ ∃ j < N, gridIE … j`, every `i < N` with
     `IsSign … i` satisfies `Fits ω a s i` (the `B = 3115008` inserted `starQuery`
     asks precede every `Raw.sign` in `tω ω`, conjoined with `Keep ω.1 a s` so
     honest-all is carried into `ILaunch`);
   * `hIL : ∀ ω a s, ILaunch … (Active ω a s) (Fits ω a s) → I ω.1 a s`
     (satisfied by `id` on `Us` when `I` is defined as `ILaunch` on `Us` and
     `False` off `Us`).

4. **Verification and core-signal branch on usable exteriors (still to be supplied by R9, using call floors G and F):**
   * `so`: `StepsOff pg (key a s) (gridDest …) (gridService …) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIE …) (IGen …) False (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s) P (xsA ω a s) (yA ω a s) N`.
     Proving that the `R_B`-padded suffix tree `tω ω` reaches the winning
     verification within `N = Q - 6` steps on `Keep` consumes the keygen call
     floor **G** (`380724` calls) and the signing call floor **F** (`3217187`
     calls per successful sign), together with upper identification and lower
     helper-closure descent (`covered_of_mem`, `local_step`);
   * `signal`: under `Keep`, `¬ IGen`, `¬ ∃ j < N, gridIE … j`, and full agreement
     `∀ i ≤ N, real … i = Run … i`, `Scan2754P.event P (xsA ω a s) (yA ω a s) → η ω.1 a s`.
     *(Note on stacked branch `opus-h1-signal`,
     `b4034c14c793219c71796c98162cbbce3ac6609b`:
     `ReaderSignal2752.signal_of_parts` reduces `signal` further to three R9
     obligations: `bytes : Keep → Signed → False`,
     `issueLog : … → event P xsA yA → ¬ Signed → Core`, and `hη : Core → η`.)*

5. **Hit counts, nonnegativity, live fees, and policy budget (still to be supplied by R10, coordinated with R6):**
   * `hD0`, `hM`, `hA`: bounding `ind (∃ i < N, HitDQ … i) ≤ D0`,
     `ind (∃ i < N, HitMid … i) ≤ M`, `ind (∃ i < N, HitUp … i) ≤ A` on `Us`
     (by defining `D0, M, A` as step-summed hit counts on `Us` and `0` off `Us`;
     note `M` must be the full step count `middleCount`, not merely the
     `{0, 1}` existential indicator, because `M` also appears in `hKb`);
   * `hJ : ∀ ω : {ω // Us ω}, (J (states (xω ω) (gridService Δω dω ω) (tω ω) N) : ℚ) ≤ Jx ω.1`;
   * `d0, m0, a0, z0, j0`: nonnegativity of `D0, M, A, Z, Jx` on all `Ω₀`;
   * `eD`, `eM`, `eA`: the three fibre-averaged live-fee bounds
     `∑ D0 ≤ ∑ H0`, `∑ M ≤ readerGamma * ∑ Z`, `∑ A ≤ ∑ Hu`;
   * `budget`: pointwise policy-fee inequality
     `floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s + Hu ω a s + floorQ * star ω a s ≤ T ω a s`,
     with `T` and `η` synchronized with the R6 readout `4 f + T + η` via terminal
     replay (`ReaderTop2752 §2`).

6. **Per-exterior residual bounds on all `Ω₀` (still to be supplied by R9):**
   * `hIb` (inactive-launch projection bound via `NonceRisk §1`),
   * `hKb` (marker count bound `119808 · ∑ Kc ≤ ∑ star + 119808 · ∑ M + 3115008 · 2^40 · 2^256 · ind (¬ Us ω)`),
   * `hLb` (linked-output exception bound `∑ ind L ≤ 2^256 · (6 · N · floorQ^2)`).

---

#### Concrete satisfying instances and non-triviality

* **No empty or contradictory domain constraints.**
  * Inspection of `MData V` (`src/Uniform2752CoupledMiddle.lean:69`) shows one
    implicit inhabitance requirement on `V`: `MData.sel : Ring → Bool → V`
    requires `V` to be non-empty whenever `{ω // Us ω}` is non-empty (taking
    `V := Empty` with a usable element would make `G` uninhabited; `V := Unit`
    or the physical middle-variable index type is inhabited).
  * In `ReaderGateOff`, `Δω ω` is independent of `(a, s)` while `(G ω a s).sk = key a s`
    varies over all `2^256` pairs. These are jointly consistent because `Deep sz K`
    (`src/Uniform2752CoupledDeepRule.lean:82`) contains no `sk`, `T`, `T₀`, or
    `Inst` field: keeping `Q, zavail, M, hid, R, U, bg` dependent only on `ω`
    makes `gateOther fams4 bg` independent of `(a, s)`, satisfying `hΔ`, `hk`,
    `ho`, and `hb` simultaneously across the entire `Fin (2^128) × Fin (2^128)`
    grid.

* **Closed concrete instance (exercising both usable and unusable branches with `0 < ∑ X`).**
  * Set `sz := Alias29.U2752.images2752.sizes`, `K := Empty`, `V := Unit`,
    `Ω₀ := Bool` (`Fintype.card Ω₀ = 2`), `Us := fun b => b = true`
    (`|{ω // Us ω}| = 1`, `|{ω // ¬ Us ω}| = 1`), `ε := 1 / 2`, `N := 1`,
    `pg := ShrincsGolf.Submission.machinePrograms Alias29.U2752.images2752`,
    `P := Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval.point2752`,
    and `y := (0 : Fin (2^256))`.
  * On the usable witness `ω₀ = ⟨true, rfl⟩`, take `tω _ := Raw.done true`,
    `xω _ := fun e => Empty.elim e.1`, `dω _ := fun _ => 0#256`,
    `loc₀ : Loc := (0, ⟨2, by decide⟩, 0, 0)`,
    `Q₀ : QData := ⟨fun _ => False, fun _ => (loc₀, loc₀), fun _ => 0, fun _ => False, fun _ => 0#256⟩`,
    `zavail₀ := fun _ _ => false`,
    `M₀ : MData Unit := ⟨fun _ => .none, fun _ => [], fun _ => 0, fun _ => ∅, fun _ => none, fun _ _ => ()⟩`,
    `hid₀ := fun _ _ => False`,
    `R₀ : RData := ⟨∅, fun _ => False, fun _ => 0#256⟩`,
    `U₀ : UData sz := ⟨∅, fun _ => False, fun _ => False, fun _ => False, fun _ => 0#256, fun _ _ => false, fun _ => 0, fun _ => 0⟩`,
    `bg₀ := fun _ => 0#256`, and `Δ₀ : Deep sz Empty` with
    `siteOK := fun _ _ => True` (`AllSites Δ₀`), `avail := fun _ _ => false`,
    `U := fun _ => 0`, `D := fun _ _ => 0#256`, `bg := bg₀`,
    `other := gateOther (fams4 U₀ R₀ Q₀ zavail₀ M₀ hid₀ …) bg₀`,
    `grant := fun _ _ e => Empty.elim e.1`, `sign := fun _ _ _ => none`.
    For each `(a, s)`, define `G ω₀ a s` with `Δ := Δ₀`, `T := bg₀`, `T₀ := bg₀`,
    `sk := key a s`, `Inst := fun _ => False`: all 18 `ReaderGateOff` proof
    fields plus `hΔ` and `hk` hold immediately (`rfl` or vacuity on `∅`/`False`).
  * **Witness A (signal/mark payment):** Set `X := fun _ _ _ => 1`
    (`∑ X = 2 · 2^256 > 0`), `Keep := fun b _ _ => b = true`,
    `η := fun b _ _ => b = true`, `I := fun _ _ _ => False`,
    `L := fun _ _ _ => False`, `Active := fun _ _ _ _ => True`,
    `Fits := fun _ _ _ _ => True`, `xsA := fun _ _ _ => []`,
    `yA := fun _ _ _ => 0`, and `D0, M, A, H0, Z, Hu, T, Kc, star := 0`,
    `Jx := 0`. On `Raw.done true`, `IsSign` is `False` (discharging
    `lastWriter`, `fits`, `hIL`), `StepsOff` has antecedent `¬ η true a s = ¬ True`
    (discharging `so`), `signal` has conclusion `True`, `states … 1` has `J = 0`,
    and all 26 hypotheses of `installedPath2752_gates` (and all 20 of
    `installedPath2752`) hold, yielding the strict non-trivial bound
    `2 · 2^256 ≤ 1 · 2^256 + 1 · 2^256 + 2 · 2^256 · launchDelta (1/2) + 2 · 2^256 · (6 · floorQ^2)`.
  * **Witness B (live-fee payment with `η = False`, `T > 0`):** Take one
    non-deep, non-form query `q₁ : Query := ⟨1, 0#512⟩` (`Shape q₁` holds by
    `q₁.1 ≠ 0`), set `U₁.cells := {q₁}`, `U₁.chain := fun q => q = q₁`,
    `U₁.phys := fun q => q = q₁`, `U₁.uavail := fun _ _ => false`,
    `U₁.liveOp := fun _ => 0`, `U₁.liveLab := fun _ => 0` (`PhysLive U₁` and
    `UpShape U₁` hold), and `tω _ := Raw.ask q₁ (fun _ => Raw.done true)`. At
    step `0 < 1`, `HitUp` (and hence `gridIE`) fires, so `¬ ∃ j < 1, gridIE … j`
    is `False` (discharging `lastWriter`, `fits`, `so`, `signal` even with
    `η := fun _ _ _ => False`), while `A true a s := 1`, `Hu true a s := 1`,
    `T true a s := 1` (and `0` on `false`) satisfies `hA`, `eA`, and `budget`
    with `T > 0` and `η = False`.

* **Downstream fit and definitional seam checks.**
  1. **Exact match with `actionTable2752` row 1 (`rfl`).**
     `readerM` (`src/ReaderPath2752.lean:45`) is definitionally equal (`rfl`) to
     `Uniform2754.Menu.m` (`src/Uniform2754Menu.lean:92`); `readerGamma` is
     definitionally equal (`rfl`) to
     `Uniform2754.Menu.Transport.Probe.ceiling`
     (`src/Uniform2754TransportBottomDriverProbe.lean:15`); and `readerGamma'`
     is definitionally equal (`rfl`) to `(actionTable2752 1).fee`
     (`src/Uniform2752FinalPExtMeterRates.lean:70`). Thus `budget` matches the
     installed meter rates with no adapter inequality.
  2. **Exact match with R11 (`ReaderTop2752 §§4–5`).**
     For any inhabited `Ω₀` (`0 < Fintype.card Ω₀`) with `hε`, dividing the
     conclusion of `installedPath2752` / `installedPath2752_gates` by
     `W = (Fintype.card Ω₀ : ℚ) * (2^128 * 2^128) > 0` produces
     `E_inst X ≤ ε + E(T + ind η) + launchDelta ε + 6 * N * floorQ^2`,
     where `launchDelta ε = 1 / 2^1500 + 3115008 * 2^40 * floorQ * ε`
     (`src/Uniform2752PlayerResidual.lean:69`) and `N = Q - 6`, matching
     equation (4) of [ReaderTop2752](ReaderTop2752.md) and equation (1) of
     [ReaderPath2752](ReaderPath2752.md) term for term.
