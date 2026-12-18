# OwnersHot plausibility + class-offset check

Worktree T = `uniform2754/hybrid-work/leader/record2756/trade2755`.
Shared branch B = `origin/main`.
All files below are in T (local worktree) unless noted.

`OwnersHot` is declared, with its `sorry`, in **`Uniform2754CarrierPinClassM.lean`**
(`OwnersHot` def ~`:238`, `ownersHot` sorry ~`:255`). The authors flag it there as
"the one genuine new argument" and warn: "if an owner lane can die before `s`,
`PinIndexM` is the wrong closed form."

---

## Task 1 — is OwnersHot plausible?

### 1. Definitions (file:line)

| symbol | file:line | meaning |
|---|---|---|
| `wins k n j m` | `Uniform2753CarrierBridge.lean:20` | `univ.filter (fun z => completeClass j (span j) (span_le j) m k n z.1 z.2)` |
| `completeClass i h hh j` | `Uniform2754HighSourceOrbitClasses.lean:13` | `whole i h k n b x ∧ classOf (selected … x b).length = j` |
| `classOf m` | `Uniform2754HighSourceOrbitClasses.lean:11` | `⟨min 8 (m-3), …⟩` |
| `span j` | `Uniform2754ChainRepairPhysicalClasses.lean:18` | `min 11 (45-j)` (the cover window `h`; so `wins` uses `i := j`, `h := span j`) |
| `whole i h` | `Uniform2754HighSourcePartition.lean:13` | `deepAt i … ∧ completeAt k a x i h` |
| `selected` | `Uniform2754HighSourceMenu.lean:13` | `if whole … then (physicalShapes …).choose else []` |
| `physicalShapes` | `Uniform2754HighSourceShape.lean:49` | builds the cover: `Cover.Complete …`, length `≥3`, `shape …` |
| `Cover.Complete f p t h xs` | `Alias29CoverComplete.lean:9` | `(profile f p t h).Trail 0 (size h) (-1) 0 xs` (the cover is complete) |
| `owners xs` | `Uniform2754HighSourceOwners.lean:12` | `xs.toFinset.image Cover.Mark.key` (distinct marked lanes) |
| `shape k w i xs b` | `Uniform2754HighSourceReentry.lean:15` | `∀ z∈xs, matchesAt k w i z (b z.key)` |
| `matchesAt w i z x` | `Uniform2754HighSourceAssigned.lean:13` | `(siblingFrame w i).atSite z.i ((Event.path k x).site (i+1+z.i)) (1024+z.x)` — lane sits at/adjacent to target at date **`i+1+z.i`** |
| `firstContact k B r x v` | `Uniform2754HighSourceOrbitFirstRoleFirstPick.lean:21` | `contact k B r x v ∧ (minimal lag) ∧ (minimal |offset|)` |
| `contact k B r x v` | same, `:18` | `allowed B v ∧ visit k B ⟨(path k r).site B,false⟩ v x` — a **`visit`** (adjacent, not co-located) at date `B` |
| `fc_exists` | `Uniform2754HighLoadCarrierFits.lean:742` | `B≤35 → ∃ v, firstContact k B r y v` |
| `seedsOf B b vs i` | `Uniform2754HighLoadCarrierFits.lean:981` | `(start B (turnTape (b i)) (vs i), turnTape (b i))` |
| `start B a v` | `Uniform2754ChainRepairRewind.lean:42` | `backward a (B+v.lag) (siteAt v.offset)` |
| `simulated B a v` | `Uniform2754ChainRepairRewind.lean:43` | `through a (start B a v)` (`= play (seedsOf…)`) |
| `play s` | `Uniform2754ChainRepairSource.lean:17` | `through s.2 s.1` |
| `goal B t` | `Uniform2754ChainRepairPopulation.lean:42` | `through t (backward t B (siteAt 0))` |
| `live a w s` | `Uniform2754ChainRepairPhysicalChoices.lean:17` | `(Reentry.slot a w s 0).central` |
| `slot a w s n` | `Alias29ContactsRun.lean:43` | `event a w (s+n)` |
| `event a w t` | `Alias29ContactsEvents.lean:115` | `emit (a.site t) (a.dir t) (w.site t) (w.dir t)` |
| `(emit …).central ↔ x=y` | `Alias29ContactsEvents.lean` (`startEq`) | centrality = **same site** |
| `hotOf B s b x vs l` | `Uniform2754HighLoadCarrierClose.lean:53` | `live (play (seedsOf B b vs l)) (goal B (turnTape x)) s` |
| `pinHot (pinIndex B s z vs) = hotOf …` | `Uniform2754HighLoadCarrierPinClose.lean:265` (`pinIndex_pools`) | hot vector of the key index **is** `hotOf` |
| `centersAt a w t` | `Uniform2754ChainRepairSupport.lean:12` | `univ.filter (fun i => (a i).site t = w.site t)` |

**No `Cover.Complete`-style owner-is-live obligation exists.** `selected` must only satisfy
`Cover.Complete` + `shape` (marks match the physical path at their own dates) + length bounds.

### 2. What the pieces say

- Unfolding: `hotOf B s b x vs l = (event (simulated B (turnTape (b l)) (vs l)) (goal B (turnTape x)) s).central`,
  and by `startEq`/`sameCenter` (`Alias29ContactsRun.lean`) this is **`true ⟺ the lane's
  reconstructed first-contact trajectory and the goal trajectory occupy the same site at the
  single date `s`.** `s` is the offered start: `j ≤ s ≤ 36`, `s % 4 = 0` (`carrier_price`,
  `Uniform2754HighLoadCarrierClose.lean`).

- An **owner lane** is a lane with a `Cover.Mark`; via `shape`/`matchesAt` its head mark pins
  it at/adjacent to the target **at its own mark date `i+1+z.i = j+1+(heads).i`**, with
  `(heads).i ∈ [0,9]` (dates `[j+1, j+10]`), plus an optional return mark at `i+1+10 = j+11`
  (`Uniform2754HighSourceReentry.lean`, `Uniform2754HighSourceOwners.lean`
  `atMostTwo`/`returnInfo`).

- So **"owner" fixes co-location at some mark date in `[j+1, j+11]`; "hot at `s`" fixes
  co-location at the single offered date `s`** (up to 36, a multiple of 4). These are different
  dates in general.

- **Monotonicity of `live`/centrality in `s`: there is none, in either direction.** The only
  adjacent-step lemma is `carry` (`Alias29ContactsRun.lean`): `(slot a w s n).live =
  (slot a w s (n+1)).central`. A centered pair with matching direction (`follow`,
  `live=true`) stays centered next step; a centered pair with opposite direction (`depart`,
  `live=false`) is **not** centered next step. `quiet` (same file) only propagates
  **non-centrality** forward (absent arrivals) — the wrong direction for OwnersHot (it helps
  show a lane stays dead, not alive). There is no "central at `t` ⟹ central at `s`" lemma, and
  none can hold generally because the lane and goal are driven by **different tapes**
  (`turnTape (b l)` vs `turnTape x`).

- The reconstructed seed is anchored only at date `B = j`, and even there the first contact is
  a **`visit`** (adjacent, `central = false` at `B`), not a co-location. The fits/landing
  machinery (`fits_of_event'`, `offered_of_event`) pins centrality of `play∘seedsOf` against
  `goal` at the fixed date **36** (`central … 36 T`, see `Uniform2754HighLoadCarrierClose.lean`
  docstring and `Uniform2754HighLoadCarrierFits.lean`), **not at `s`** and not at the owner mark
  dates.

### 3. Verdict — likely FALSE as stated (undetermined, leaning false)

`OwnersHot` claims every owner lane is co-located with the goal at the single offered date `s`.
Winning only forces each owner to be co-located **at its own mark date** in `[j+1, j+11]` (and
the fits closure separately pins a landing/center structure at date **36**). Nothing links
those to centrality at an arbitrary `s`, and centrality is provably **not** monotone in time.

**Counterexample shape.** A class-`m` win whose selected cover has an owner lane `l` with its
head mark at an early/mid date (e.g. `(heads).i` small, contact near `j+1`) that then departs
(a `depart`/`send` after the mark). At the offered start `s` (e.g. `s = 36`, well past
`j+11` since `j ≤ 26`), `l`'s reconstructed first-contact seed need not share the goal's site,
so `hotOf B s … l = false`: `l` is an owner but not hot. Then `hotCount` can fall below
`m+1` even though `owners.card ≥ m+1` (`owners_class`, proved), so the encode index escapes
`PinIndexM` and `pinClass_hot_of_owners` fails.

**What would make it true / what decides it.** The claim becomes provable only if `s` is fixed
(the intended anchor looks like `s = 36`) **and** there is a separate invariant forcing every
owner mark to persist to centrality at that date — i.e. `owners (selected …) ⊆
centersAt (simulated …) (goal …) s`. The repo has no such lemma. The decider is exactly the
offline check the file itself asks for: run the encode and test whether
`owners (selected k n B (span B) … z.2 z.1) ⊆ { l | hotOf B s z.1 z.2 (rolesOf …) l }`
over the class-`m` wins at the deployed `s`. If it fails for any owner, `PinIndexM` must be
replaced (any superset of `classImage`, sound by `priceOn_mono`, already proved).

**Safe fallback already present:** `classImage` + `pinClass_image` +
`carrier_price_pin_index_image` are sorry-free and class-aware; only closed form is lost.

---

## Task 2 — class offset (Python `Uniform2754ChainRepairPhysicalBulk.py:120-141`, on B)

Relevant code:
```
for c in range(3): z[c:c+q+1] += p[c]*mult/1024**c      # ~:131, z has length q+3
...
for m in range(3,12):
    ...
    z = row[m] if m<11 else 2*sum(row[m:])              # ~:139 (m=11 ⟹ 2*sum(row[11:]))
```

Lean side (`Uniform2754CarrierPinClassM.lean`, `owners_class`; `Uniform2754HighSourceMenu.lean`
`menuValid`; `Uniform2754HighSourceCensus.lean` `census`/`repeatedSet`;
`Uniform2754HighSourceOrbitClasses.lean` `classOf`/`counted`):
- `length = (owners xs).card + (repeatedSet xs).card`, `repeatedSet = owners.filter returns`,
  `(repeatedSet xs).card ≤ 2`.
- `classOf length = min 8 (length - 3)`; `counted`: class `j<8 ⟹ length = j+3`;
  class `j=8 ⟹ length ≥ 11`.

**All three claims confirmed:**

1. **Python degree `c + h` = Lean `length`.** Python files each charge at array index
   `m = c + h`, where `c` = alias count (`range(3)`, so `c ≤ 2`) and `h` = fresh degree
   (`range(q+1)`). This matches Lean `length = repeatedSet.card + owners.card` with
   `c ↔ repeatedSet.card (≤ 2, the returns/aliases)` and `h ↔ owners.card (distinct lanes)`.
   Hence `c + h = repeatedSet.card + owners.card = length`. ✓ (the file's own comment states
   this twin explicitly, ~`:27`).

2. **Python column `m` ↔ Lean class `m - 3`.** The read `row[m]` is indexed by the total
   degree `m = length`. Lean class `= min 8 (length-3)`. For `m = 3..10` (i.e. `length ≤ 10`),
   `min 8 (m-3) = m-3`, so Python column `m` ↔ Lean class `m-3` (columns 3..10 ↔ classes 0..7).
   ✓ (matches `counted`: `j<8 ⟹ length = j+3`).

3. **Python tail `m ≥ 11` ↔ Lean class 8.** `2*sum(row[m:])` at `m=11` aggregates every degree
   `≥ 11`. Lean `min 8 (length-3) = 8` for all `length ≥ 11`. So the whole `≥ 11` tail collapses
   to the single saturating class 8. ✓ (matches `counted`: `j=8 ⟹ length ≥ 11`). The
   `2*`/`ratio = 2049/1024 when b-t==10` handling corresponds to the return (`returns`/`i=10`,
   `returnInfo ⟹ h=11`) that populates the tail.
