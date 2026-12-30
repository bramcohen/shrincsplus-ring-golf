# Transcription-grade closure of interior leaves J1, J2, and J3 at 2,752

Target theorem:

```lean
theorem interior_joint_2752 :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271 / 2
```

together with the stronger integer-tick inequality

```lean
theorem interior_joint_ticks_2752 :
    2 ^ 20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2224520771
```

over the 75 interior width-load pairs $(k, q) \in \mathrm{Fin}\,3 \times \{4, \dots, 28\}$ ($u = 16 \cdot 2^k \in \{16, 32, 64\}$). This note specifies **one unified plan** at transcription grade (every finite Lean type, function, recurrence relation, inequality, and kernel evaluation module written explicitly, with Lean build cost engineered in) that simultaneously closes leaves **J1**, **J2**, and **J3** of [WrittenCoverage2752](WrittenCoverage2752.md) and bridges in three lines to every top-level `hM1` consumer on `main`.

---

## 1. Cheapest Check First: Plan Selection, Exact Margins, and Top-Level Bridges

### 1.1 Exact comparison of the three interior plans on `main`

Let $\mathrm{bill} := \mathrm{Ordinary2754.Triple.Repair.Lag.Physical.totalCost}\;\mathrm{exactRows}$. At tick scale $2^{20}$ ticks per $\mu\mathrm{G}$, the `images2752_low_bill` cap $J \le 4271/2 = 2135.5\;\mu\mathrm{G}$ ([SecurityClose2752](../../src/SecurityClose2752.lean), line 49) equals

$$2^{20} \cdot \frac{4271}{2} = 524{,}288 \times 4271 = 2{,}239{,}234{,}048 \text{ ticks}.$$

Across all 75 pairs, the helper spill ceiling $\sum_{k,q} \mathrm{spillTicks}(k, q) = 3{,}752{,}528$ ticks is already proved on `main` via `spill_ceil` ([Uniform2752InteriorFoldSpill](../../src/Uniform2752InteriorFoldSpill.lean)). The three candidate plans compare as follows:

| Plan | Case set & count | Kernel & join theorem | Non-spill ticks | Total ticks ($+\;3{,}752{,}528$) | Value ($\mu\mathrm{G}$) | Margin vs $4271/2$ ($2{,}239{,}234{,}048$ ticks) | Lean kernel cost & infrastructure |
|---|---:|---|---:|---:|---:|---:|---|
| **Plan 1 (Selected + unpacked `matrixKernel`, pair-rounded)** | `Bands.cases selected`: **9,704** cases | `matrixKernel` via `jointPairs` (§4.4) | `≤ 2,220,768,243` | **`≤ 2,224,520,771`** | **`≤ 2,121.468326`** | **`≥ +14,713,277` ticks (`≥ +14.031674` $\mu\mathrm{G}$)** | Reuses Matrix, Core, Value and Shape. See §4 for the proposed 138 shards and the benchmark still needed. |
| Plan 1b (Selected + 20-bit affine reference, per-case rounded) | `Bands.cases selected`: 9,704 cases | `matrixKernel` via `Bands.joint_of_route` | `≤ 2,220,773,147` | `≤ 2,224,525,675` | `≤ 2,121.473003` | `≥ +14,708,373` ticks (`≥ +14.026997` $\mu\mathrm{G}$) | Same kernel, 9,704 `tick_of_nat` checks instead of 75 |
| Plan 2 (Fixed-limit `[1,2,3,6,12,q]`) | `InteriorFold.cases`: 21,114 cases | `InteriorFold.joint_of_route` | `2,235,444,995` | `2,239,197,523` | `2,135.465168` | `+36,525` ticks (`+0.034832` $\mu\mathrm{G}$) | **Rejected:** $402.8\times$ smaller margin; $\sim 130$ thread-hr scalar cost; $0$ `InteriorBand*` physical/sieve modules target `InteriorFold.cases` |
| Plan 3 (Selected + old unpacked scalar `xOf`) | `Bands.cases selected`: 9,704 cases | `Bands.joint_of_kernel` | `2,526,828,315` | `2,530,580,843` | `2,413.349956` | **$-291,346,795$ ticks ($-277.849956$ $\mu\mathrm{G}$, FAILS)** | **Rejected:** exceeds $4271/2$ by $277.85\;\mu\mathrm{G}$; unpacked `ValueCheck` literals take $\sim 10$ GB source |

Plan 1 uses the existing unpacked matrix evaluator with pair rounding. Its exact-table slack is $14{,}713{,}277$ ticks. With the [16-bit handoff](InteriorHandoff2752.md) and $λ=257/256$, scaling the whole total costs $⌈257 · 2{,}224{,}520{,}771 / 256⌉ = 2{,}233{,}210{,}306$ ticks, leaving $6{,}023{,}742$ ticks. Scaling only the non-spill terms gives $3{,}752{,}528 + ⌈257 · 2{,}220{,}768{,}243 / 256⌉ = 2{,}233{,}195{,}647$ ticks. Both choices retain the same band shards and cs75. The arithmetic is independent of the kernel timing and memory measurements.

### 1.2 Three-line bridge to `images2752_low_bill` and `images2752_low_bill_of_bands` (zero $9{,}704 \leftrightarrow 21{,}114$ bridge)

No case-by-case translation between `Bands.cases selected` (9,704 cases) and `InteriorFold.cases` (21,114 cases) is needed. Both `InteriorFold.joint_of_route` ([Uniform2752InteriorFoldRoute](../../src/Uniform2752InteriorFoldRoute.lean)) and `jointPairs` (§4.4 below; cf. [BandPort2752](BandPort2752.md) §2) invoke `joint_of_rows` ([Uniform2752InteriorFoldRows](../../src/Uniform2752InteriorFoldRows.lean)) directly on `Helpers.A, Helpers.B₁..B₄` and `spill_ceil`, producing a closed upper bound on $\mathrm{bill} = \mathrm{totalCost}\;\mathrm{exactRows}$.

From `interior_joint_ticks_2752 : 2 ^ 20 * bill ≤ N_ticks` (where $N_{\mathrm{ticks}} = 2{,}224{,}520{,}771$ at $\lambda = 1$, or $N_{\mathrm{ticks}} = 2{,}233{,}210{,}306$ under the $\lambda = 257 / 256$ share handoff of [InteriorHandoff2752](InteriorHandoff2752.md); both satisfy $N_{\mathrm{ticks}} \le 2{,}239{,}234{,}048 = 2^{20} \cdot (4271 / 2) < 2{,}530{,}580{,}843$), all top-level `hM1` consumers on `main` follow in three lines:

```lean
/-- Exact conclusion required by `SecurityClose2752.images2752_low_bill`
    (at `F = 1136, J = 4271/2, L = 1144`) and `Uniform2752SecurityInputsFold`
    (valid for both N_ticks = 2224520771 at λ = 1 and N_ticks = 2233210306 at λ = 257/256). -/
theorem interior_joint_2752 {N_ticks : ℚ} (hN : N_ticks ≤ 2233210306)
    (h : 2 ^ 20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ N_ticks) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271 / 2 := by
  have h1 : Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2233210306 / 2 ^ 20 :=
    (le_div_iff₀ (by norm_num : (0 : ℚ) < 2 ^ 20)).mpr (by linarith)
  exact h1.trans (by norm_num : (2233210306 : ℚ) / 2 ^ 20 ≤ 4271 / 2)

/-- Simultaneous conclusion for `LowBalance2752.images2752_low_bill_of_bands`
    and `SecurityBands2752.images2752_security_of_bands`. -/
theorem interior_joint_bands_cap_2752 {N_ticks : ℚ} (hN : N_ticks ≤ 2233210306)
    (h : 2 ^ 20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ N_ticks) :
    2 ^ 20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 :=
  (h.trans hN).trans (by norm_num)
```

With grouped retain $F = 1136$ (`retain ≤ 1136 + 123/1000`, where $1016.573717 + 117.578906 = 1134.152623 \le 1136$) and `lateSum2752 : lateSum ≤ 1144` ([Uniform2752LatePort](../../src/Uniform2752LatePort.lean)):
1. `SecurityClose2752.images2752_low_bill` ([SecurityClose2752](../../src/SecurityClose2752.lean), lines 44–52) closes `hM1` at $(F, J, L) = (1136, 4271/2, 1144)$ with $14.031674\;\mu\mathrm{G}$ interior margin below $J = 4271/2$ and $296\;\mu\mathrm{G}$ retain margin below $F \le 1432$ (total `hM1` slack $310.031674\;\mu\mathrm{G} = 325{,}091{,}773$ ticks below $F + J + L \le 4711.5$).
2. Every one of the 9,704 band numerators of `matrixKernel` satisfies $y^{\mathrm{mat}}_{k,q,c} \le y^{\mathrm{aff}}_{k,q,c} \le \mathrm{xOf}(\mathrm{bandsAt}\;k\;q)\;c$ (since `matrixKernel` uses exact `Slot.excluding` and exact `Value.advance` without 20-bit affine or mantissa-shift upward rounding, while $y^{\mathrm{aff}}_{k,q,c} \le \mathrm{xOf}$ has worst nonzero ratio $941{,}740\;\mathrm{ppm} < 1$), so `Certified matrixKernel` ([Uniform2752InteriorBandAssembly](../../src/Uniform2752InteriorBandAssembly.lean), lines 22–24) also holds if desired, though `jointPairs` does not even need `Certified`.

---

## 2. Leaf J1 — Finite Description Type `Desc`, `PathsAt`, Pointwise `Covers`, and `dom`

This section replaces the prose schedule description of [BandSchedule2752](BandSchedule2752.md) §§1–4 and [BandCover2752](BandCover2752.md) with an explicit finite Lean type `Desc k q`, explicit `PathsAt (Desc k q) k q`, and a complete factorized proof of `Covers` and `dom` on `Bands.cases selected` citing every supporting Lean theorem on `main`.

### 2.1 Explicit finite description type `Desc k q` and `Fintype` instance

Fix $k : \mathrm{Fin}\;3$ ($u = 16 \cdot 2^{k.\mathrm{val}}$) and $q : \mathbb{N}$. Outside $4 \le q \le 28$, set `paths := ∅` and `mass := 0`, for which `PathsAt.pos` and `PathsAt.valid` hold vacuously. For $4 \le q \le 28$ (so `Fin q` is nonempty), every choice made on a draw $(a, r) \in \mathrm{Bucket}\;q \times \mathrm{Ticket}$ in

$$E(k, q, a, r) \;:=\; \mathrm{interiorD}\;k\;q\;a\;r \;\wedge\; \mathrm{Helpers.A}\;k\;q\;a\;r$$

comes from a bounded finite domain:

1. **First date and branch:** $j \in \{1, \dots, 27\}$ represented as `date : Fin 28` (with $1 \le \mathrm{date.val} \le 27$), and `triple : Bool`.
2. **Center runs, arrivals, exits, and unresolved masks across the 11 four-turn blocks $b \in \mathrm{Fin}\;11$ (turns $0, \dots, 43$):**
   First define one reusable finite type for an ordered tuple of at most `maxLen` distinct elements of `α` (using only `Sigma`, `Fin`, function space, and a decidable `Function.Injective` subtype, so Mathlib's `Sigma.instFintype`, `Pi.instFintype`, and `Subtype.fintype` synthesize `DecidableEq` and `Fintype` automatically):
   ```lean
   abbrev InjTuple (maxLen : ℕ) (α : Type) [DecidableEq α] [Fintype α] : Type :=
     Σ m : Fin (maxLen + 1), { f : Fin m.val → α // Function.Injective f }

   def InjTuple.toList {maxLen : ℕ} {α : Type} [DecidableEq α] [Fintype α]
       (t : InjTuple maxLen α) : List α :=
     List.ofFn t.2.1
   ```
   Using `InjTuple`:
   - `initCenters : Finset (Fin q)` (the active center labels at turn $0$, $|C_0| \le q \le 28$).
   - `blockExits : Fin 11 → Fin 29` (number of runs exiting in block $b$; on `Helpers.A`, $d_b \le q \le 28$ for all $b$, and the first nine blocks $b \in \mathrm{Fin}\;9$ feed `adjusted k (fun b => (x.blockExits b.castSucc).val)`).
   - `blockCenters : Fin 12 → Fin 29` (entering center counts $c_b$ at boundary $4b$: $c_0 \le q \le 28$, $c_1 \le 18$, $c_b \le 12$ for $2 \le b \le 11$ by `Helpers.A` in [Uniform2752InteriorFoldHelpers](../../src/Uniform2752InteriorFoldHelpers.lean)).
   - `unresMask : Fin 11 → Fin 16` (the actual 4-bit unresolved mask $\bigvee_{l=0}^3 2^l \cdot [t = 4b+l \text{ unresolved}]$ of block $b$, kept unmodified even when a later slot is freed).
   - `extraArr : Fin 44 → InjTuple 14 (Fin q)` (the ordered distinct non-compulsory extra arriving helper labels at turn $s$, length $(x.\mathrm{extraArr}\;s).1.\mathrm{val} \le 14$).
   - `compulsoryArr : Option (Fin 44 × Fin q)` (if First Lemma 1a lands in the all-zero oriented-turn case where the near endpoint at age $z \in \{0, \dots, 5\}$ equals `Near.siteA w (j + 1 + z)` and its chosen label $\ell_0$ satisfies `Helpers.ArrivesAt k r (a ℓ_0) (j + 1 + z)`, record `(⟨j + 1 + z, _⟩, ℓ_0)` here and omit $\ell_0$ from `extraArr ⟨j + 1 + z, _⟩`; otherwise `none`).
3. **First-sibling depth-9 witness at $j$:**
   - `largeArcs : Finset Sieve.Large.Arc` (the inclusion-minimal subset $A \subseteq \mathrm{Sieve.Large.pool}\;f\;p\;(j+1)$ of occupied ages $0, \dots, 5$ produced canonically by `Sieve.Large.route` in [Uniform2752InteriorBandSieve](../../src/Uniform2752InteriorBandSieve.lean), line 51; `Arc = Fin 6 × Fin 33`, which carries `DecidableEq` and `Fintype`).
   - `smallSeq : InjTuple 28 Sieve.Small.Marker` (the ordered distinct tuple $q_{\mathrm{sm}} \in \mathrm{Sieve.Small.supported}\;k_A\;(\mathrm{occupied}\;f\;p\;(j+1))$ of length $k_A = x.\mathrm{smallSeq}.1.\mathrm{val} \le q - |A| \le 28$, where `Marker = Fin 3 × Fin 257` carries `DecidableEq` and `Fintype`).
   - `nearCase : Fin 8` (`0` = no occupied retained endpoint of $A$ at $2^z$; `1 + f` for $0 \le f \le 5$ = first oriented `1`-turn among `Near.ob w j 0 .. z` occurs at index $f \le z$, freeing ordinary slot $t_{\mathrm{free}} = j + 1 + f$; `7` = all $z + 1$ bits `Near.ob w j 0 .. z` equal `false`, hitting `Near.siteA w (j + 1 + z)`).
4. **Ordinary-slot monomial choices for $t \in \mathrm{Fin}\;44$:**
   - Define the finite union of all late end-tree families ([Uniform2752InteriorBandLateTree](../../src/Uniform2752InteriorBandLateTree.lean), line 10, where `Contacts.EndTree.Mark = ℕ × ℤ`, and [Uniform2752InteriorBandLateForest](../../src/Uniform2752InteriorBandLateForest.lean), line 10):
     ```lean
     def allLateTrees : Finset (Finset Contacts.EndTree.Mark) :=
       (Finset.Icc 1 8).biUnion fun h =>
         ({0, 1} : Finset ℕ).biUnion fun b => Contacts.EndTree.forest h b
     ```
     Because `allLateTrees` is an explicit `Finset`, its coercion subtype `{ m : Finset Contacts.EndTree.Mark // m ∈ allLateTrees }` carries automatic `DecidableEq` and `Fintype` (`Finset.Coe.fintype`) without needing `Fintype Contacts.EndTree.Mark`. Likewise `Sieve.Columns.Fanout.Key` (`Fin 8 × Fin 129`, [Uniform2752InteriorBandFanout](../../src/Uniform2752InteriorBandFanout.lean), line 14) carries automatic `DecidableEq` and `Fintype`, and `Sieve.Later.grid_cover` ([Uniform2752InteriorBandGridCover](../../src/Uniform2752InteriorBandGridCover.lean), line 12) / `Sieve.Later.actual_cover` ([Uniform2752InteriorBandActual](../../src/Uniform2752InteriorBandActual.lean), line 45) price subsets `m` directly via `Sieve.Later.coeff TK.weight T (shape k m) : ℚ` with no extra polynomial-index disambiguator needed. At each turn $t \in \{0, \dots, 43\}$, record `ordChoice : Fin 44 → OrdTerm` where
     ```lean
     inductive OrdTerm : Type
       | unit                                -- resolved slot, t = j, or freed request
       | direct                              -- singleton {D_t}
       | outer                               -- singleton {O_{t+1}}
       | earlyPoly (m : { s : Finset Sieve.Columns.Fanout.Key // s.card ≤ 4 })
           -- t ∈ (j, 35], m.1 ∈ Sieve.Later.family id S_t (polynomial TK q left), |m.1| ≤ 4
       | lateTree (m : { s : Finset Contacts.EndTree.Mark // s ∈ allLateTrees })
           -- t ∈ [36, 43], m.1 ∈ Contacts.EndTree.forest (44 - t) b
       deriving DecidableEq
     ```
     Every constructor payload is built from `Finset` and decidable subtypes over finite types (`Sieve.Columns.Fanout.Key = Fin 8 × Fin 129` and `allLateTrees`), giving `Fintype OrdTerm` directly.
   - `siteWitness : ReqSite → Option (Fin q)`: for each finite site slot $\sigma \in \mathrm{ReqSite}$ (disjoint sum `Sieve.Large.Arc ⊕ Fin 28 ⊕ (Fin 44 × Fin 4)`), the least bucket index $\ell \in \mathrm{Fin}\;q$ occupying that site (`some ℓ` when $\sigma$ belongs to the active monomials of `x`, `none` otherwise). Recording the **least** occupying helper index makes the witness map deterministic on $(a, r)$ once the monomials are chosen.
5. **Terminal guard permutation at date 44:**
   - `guardPerm : InjTuple 4 (Fin q)` (the ordered tuple $(\pi_0, \dots, \pi_{h-1})$ of $h = x.\mathrm{guardPerm}.1.\mathrm{val} \le 4$ distinct noncenter guard labels).

Bundling fields (1)–(5) into a single structure `Desc (k : Fin 3) (q : ℕ)` built solely from `Fin`, `Bool`, `Option`, `Finset`, `×`, `Σ`, and decidable subtypes over finite types gives automatic `DecidableEq (Desc k q)` and `Fintype (Desc k q)`.

### 2.2 Explicit `key`, `Realized`, `mass`, and `PathsAt (Desc k q) k q`

Define `exits9 (x : Desc k q) : Fin 9 → ℕ := fun b => (x.blockExits (Fin.castLE (by decide) b)).val`. Define the band key:

```lean
def descKey {k : Fin 3} {q : ℕ} (x : Desc k q) : PathKey where
  triple := x.triple
  date   := x.date.val
  exits  := adjusted k (exits9 x)
```

On a draw $(a, r) \in \mathrm{Bucket}\;q \times \mathrm{Ticket}$ with $4 \le q \le 28$, let $p = \mathrm{Event.tapes}\;k\;a$, $w = \mathrm{Event.path}\;k\;r$, $u_{\mathrm{dig}} = \mathrm{Event.digits} \circ a$, $v_{\mathrm{dig}} = \mathrm{Event.digits}\;r$, and let $f_j = \mathrm{Near.frame}\;w\;j$ oriented at `Sibling w j`. First define the exact `Finset (Fin q)` center, arrival, and block-exit sets and 4-bit unresolved mask on $(a, r)$ ([Uniform2752InteriorFoldHelpers](../../src/Uniform2752InteriorFoldHelpers.lean), lines 73–114, and [Uniform2752InteriorFoldCover](../../src/Uniform2752InteriorFoldCover.lean), lines 38–54):

```lean
/-- Helpers centered at the target's site at turn `t` (gives `C_0` at `0`, `C_{44}` at `44`). -/
def CentersAt (k : Fin 3) {q : ℕ} (a : Batch.Bucket q) (r : Ticket) (t : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun ℓ => Helpers.site k (a ℓ) t = Helpers.site k r t

/-- Helpers arriving to the target's next center from `arrivalSite k r s` at turn `s`. -/
def ArrivalsAt (k : Fin 3) {q : ℕ} (a : Batch.Bucket q) (r : Ticket) (s : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun ℓ => Helpers.ArrivesAt k r (a ℓ) s

/-- Entering centers plus all arrivals during 4-turn block `b`. -/
def PoolBlock (k : Fin 3) {q : ℕ} (a : Batch.Bucket q) (r : Ticket) (b : Fin 11) : Finset (Fin q) :=
  CentersAt k a r (4 * b.val) ∪
    (Finset.range 4).biUnion (fun i => ArrivalsAt k a r (4 * b.val + i))

/-- Exiting helpers of block `b`: members of `PoolBlock` not centered at `4 * (b + 1)`. -/
def ExitsBlock (k : Fin 3) {q : ℕ} (a : Batch.Bucket q) (r : Ticket) (b : Fin 11) : Finset (Fin q) :=
  PoolBlock k a r b \ CentersAt k a r (4 * (b.val + 1))

/-- Exact 4-bit unresolved mask of block `b`. -/
noncomputable def UnresMaskAt (k : Fin 3) {q : ℕ} (a : Batch.Bucket q) (r : Ticket)
    (b : Fin 11) : Fin 16 :=
  ⟨∑ i ∈ Finset.range 4,
     if Cover.Unres (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r)
          (4 * b.val + i) then 2 ^ i else 0,
   by
     calc _ ≤ ∑ i ∈ Finset.range 4, 2 ^ i := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
       _ < 16 := by decide⟩
```

**Exact cardinality identity linking `ExitsBlock` to J2 (`exitsBlock_card`) and 1-line proof of `(ExitsBlock k a r b).card ≤ q`:**
- *Upper bound `(ExitsBlock k a r b).card ≤ q`:* Since `ExitsBlock k a r b : Finset (Fin q)`, `(ExitsBlock k a r b).card ≤ (Finset.univ : Finset (Fin q)).card = q` holds in one line by `Finset.card_le_univ`!
- *Exact identity `(ExitsBlock k a r b).card = (CentersAt k a r (4*b)).card + ∑_{i<4} (ArrivalsAt k a r (4*b+i)).card - (CentersAt k a r (4*(b+1))).card` matching J2:*
  1. By `Cover.parents` ([Uniform2752InteriorFoldCover](../../src/Uniform2752InteriorFoldCover.lean), line 38) applied to `step ((Event.path k (a ℓ)).site t) (Event.turn (a ℓ) t) = step ((Event.path k r).site t) (Event.turn r t)`, any $\ell \in \mathrm{CentersAt}\;k\;a\;r\;(t + 1)$ satisfies either $\ell \in \mathrm{CentersAt}\;k\;a\;r\;t$ (with `turn (a ℓ) t = turn r t`) or $\ell \in \mathrm{ArrivalsAt}\;k\;a\;r\;t$ (`otherPar (site k r t) (turn r t) = arrivalSite k r t` and `turn (a ℓ) t = !turn r t`). Iterating 4 times gives `CentersAt k a r (4 * (b.val + 1)) ⊆ PoolBlock k a r b`.
  2. Conversely, if helper $\ell$ is centered at $t_0 \in [4b, 4b+3]$ (either entering at $4b$ or arriving at $t_0 - 1 \ge 4b$) and diverges at $t_1 \in [t_0, 4b+3]$ (`site k (a ℓ) t_1 = site k r t_1 ∧ turn (a ℓ) t_1 ≠ turn r t_1`), then for $1 \le r \le 4b + 4 - t_1 \le 4$, the signed difference $d_r \equiv \mathrm{site}(a\;\ell, t_1 + r) - \mathrm{site}(r, t_1 + r) \pmod{2049}$ satisfies $d_1 = \pm 1$ and $d_{r+1} = 2 d_r + \delta_r$ ($\delta_r \in \{-1, 0, 1\}$), so $1 \le |d_r| \le 2^r - 1 \le 15$ (`omega`). Since $d_r \notin \{0, 1024, 1025, -1024, -1025\} \pmod{2049}$, $\ell$ can neither re-enter `ArrivalsAt` at any later turn of block $b$ nor lie in `CentersAt k a r (4 * (b + 1))`. Thus `CentersAt k a r (4 * b.val)` and `ArrivalsAt k a r (4 * b.val + i)` ($i < 4$) are **pairwise disjoint**, and `Finset.card_sdiff` + `Finset.card_union_of_disjoint` yield `(ExitsBlock k a r b).card = c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b - c_{b+1}` — the **exact** integer exit count `c + m + forced - h` priced by `Core.core`, `Core.tailCell`, and J2!

Now define `Realized (x : Desc k q) (a : Bucket q) (r : Ticket) : Prop` as the conjunction of:

1. **Unique failure date and exact Finset-backed runs:** `x.date.val = InteriorFold.deepDate k a r`, `x.initCenters = CentersAt k a r 0`, `∀ b : Fin 12, (x.blockCenters b).val = (CentersAt k a r (4 * b.val)).card`, `∀ b : Fin 11, (x.blockExits b).val = (ExitsBlock k a r b).card`, and `∀ b : Fin 11, x.unresMask b = UnresMaskAt k a r b`.
2. **Canonical depth-9 large-marker thinning and branch:** `x.largeArcs = (xs_min).toFinset` where `xs_min` is the unique sorted inclusion-minimal list of `Sieve.Large.pool f_j p (j+1)` returned by `Sieve.Large.enumerate` (`Sieve.Large.route` in [Uniform2752InteriorBandSieve](../../src/Uniform2752InteriorBandSieve.lean), line 51), and `x.triple = decide (xs_min ∈ Sieve.Large.triples)`.
3. **First-cone small-marker list:** If `x.triple = true`, then `x.smallSeq.1.val = 0`. If `x.triple = false`, let $A = x.\mathrm{largeArcs}$ and let $k_A = a_{\mathrm{first}}.k\;A$ and $c_A$ be the fixed legal length and gap budget assigned to $A$ by the load-$q$ `FirstLists` catalog (`FirstLists.physical` in [Uniform2752InteriorBandEncodedCover](../../src/Uniform2752InteriorBandEncodedCover.lean), line 16, where $k_A = 0 \vee 8(k_A - 1) < c_A$ and $k_A \le q - |A|$); then `x.smallSeq.1.val = k_A` and `q_sm := x.smallSeq.2.1` lies in `Sieve.Small.supported k_A (Sieve.Small.occupied f_j p (j+1))` with every entry satisfying `Sieve.Small.inside`. Define the local first-cone rational weight
   $$\mathrm{firstCoeff}(x) \;:=\; \begin{cases} 1 & \text{if } x.\mathrm{triple} = \mathrm{true}, \\[4pt] \dfrac{\prod_{d < k_A} \mathrm{Sieve.Small.weight}(\mathrm{gaps}\;A,\;q_{\mathrm{sm}}(d))}{\mathrm{Sieve.Small.denominator}\;c_A\;k_A} & \text{if } x.\mathrm{triple} = \mathrm{false}. \end{cases}$$
4. **Near-endpoint sharing rule (First Lemma 1a, explicit `ArrivalsAt` definitions):** Let $z_{\mathrm{near}} \in \mathrm{Option}\;(\mathrm{Fin}\;6)$ be the unique age $z \in \{0, \dots, 5\}$ (if any; large right endpoints at $x = 2^z$ nest, so an inclusion-minimal set $A$ contains at most one) such that $(z, 2^z) \in A$. (Small endpoints at $x \in \{0, 2^{6+i}\}$ were already excluded by `Sieve.Small.inside`.)
   - If `z_near = none`, no slot is freed (`freeSlot = none`), `x.compulsoryArr = none`, `x.nearCase = 0`, and for every $s \in \mathrm{Fin}\;44$, $E'_s(a, r) := \mathrm{ArrivalsAt}\;k\;a\;r\;s.\mathrm{val}$.
   - If `z_near = some z`, inspect the **$z + 1$ oriented target bits** `Near.ob w j 0, …, Near.ob w j z` ([Uniform2752InteriorFoldNear](../../src/Uniform2752InteriorFoldNear.lean), line 43):
     - If the first `true` occurs at $f \le z - 2$ ($\forall l < f,\;\mathrm{Near.ob}\;w\;j\;l = \mathrm{false}$ and $\mathrm{Near.ob}\;w\;j\;f = \mathrm{true}$), the near marker at age $z = f + 2 + (z - 2 - f)$ coincides with an outer-child $X$-entry of slot $t_{\mathrm{free}} = j + 1 + f$ (`Near.first_X` in [Uniform2752InteriorFoldNearXGlue](../../src/Uniform2752InteriorFoldNearXGlue.lean), line 91); set `freeSlot = some (j + 1 + f)`, `x.compulsoryArr = none`, `x.nearCase = ⟨1 + f, _⟩`, and $E'_s(a, r) := \mathrm{ArrivalsAt}\;k\;a\;r\;s.\mathrm{val}$.
     - If the first `true` occurs at $f = z - 1$ ($z \ge 1$), the near marker equals `Cover.siteO w (j + z)` (`Near.near_O`, [Uniform2752InteriorFoldNear](../../src/Uniform2752InteriorFoldNear.lean), line 235, at $i = z - 1$, slot $t_{\mathrm{free}} = j + z = j + 1 + f$); set `freeSlot = some (j + z)`, `x.compulsoryArr = none`, `x.nearCase = ⟨1 + f, _⟩`, and $E'_s(a, r) := \mathrm{ArrivalsAt}\;k\;a\;r\;s.\mathrm{val}$.
     - If the first `true` occurs at $f = z$, the near marker equals `Cover.siteD w (j + 1 + z)` (`Near.near_D`, line 197, at $i = z$, slot $t_{\mathrm{free}} = j + 1 + z = j + 1 + f$); set `freeSlot = some (j + 1 + z)`, `x.compulsoryArr = none`, `x.nearCase = ⟨1 + z, _⟩`, and $E'_s(a, r) := \mathrm{ArrivalsAt}\;k\;a\;r\;s.\mathrm{val}$.
     - If all $z + 1$ oriented bits are `false` ($\forall l \le z,\;\mathrm{Near.ob}\;w\;j\;l = \mathrm{false}$), then by `Near.near_A` (line 168, at $i = z$) the near marker at date $s_A := j + 1 + z \le 33 < 44$ equals `Near.siteA w (j + 1 + z)` (whose `.val` is `Helpers.arrivalSite k r (j + 1 + z)`). Set `freeSlot = none` and `x.nearCase = 7`, and let
       $$O_A(a, r) \;:=\; \mathrm{Finset.univ.filter}\;\bigl(\lambda \ell : \mathrm{Fin}\;q,\;\mathrm{Helpers.site}\;k\;(a\;\ell)\;(j + 1 + z) = \mathrm{Helpers.arrivalSite}\;k\;r\;(j + 1 + z)\bigr)$$
       (nonempty because $(z, 2^z) \in A \subseteq \mathrm{pool}\;f_j\;p\;(j + 1)$), with $\ell_0 := O_A(a, r).\mathrm{min'}\;\_ \in \mathrm{Fin}\;q$ its least label (matching `x.siteWitness`). By definition of `Helpers.ArrivesAt` (`Helpers.lean:113`), $\ell_0$ arrives to center at $j + z + 2$ iff $\ell_0 \in \mathrm{ArrivalsAt}\;k\;a\;r\;(j + 1 + z)$ (i.e., `Event.turn (a ℓ_0) (j + 1 + z) = !Event.turn r (j + 1 + z)`):
       - If $\ell_0 \in \mathrm{ArrivalsAt}\;k\;a\;r\;(j + 1 + z)$, set `x.compulsoryArr = some (⟨j + 1 + z, _⟩, ℓ_0)`, $E'_{\langle j + 1 + z, \_\rangle}(a, r) := (\mathrm{ArrivalsAt}\;k\;a\;r\;(j + 1 + z)).\mathrm{erase}\;\ell_0$, and $E'_s(a, r) := \mathrm{ArrivalsAt}\;k\;a\;r\;s.\mathrm{val}$ for all $s.\mathrm{val} \ne j + 1 + z$.
       - If $\ell_0 \notin \mathrm{ArrivalsAt}\;k\;a\;r\;(j + 1 + z)$ (immediate exit of $\ell_0$), set `x.compulsoryArr = none` and $E'_s(a, r) := \mathrm{ArrivalsAt}\;k\;a\;r\;s.\mathrm{val}$ for all $s \in \mathrm{Fin}\;44$.
   - For every $s \in \mathrm{Fin}\;44$, `(InjTuple.toList (x.extraArr s)).Nodup` (automatic from `InjTuple`) and `(InjTuple.toList (x.extraArr s)).toFinset = E'_s(a, r)` (so `x.extraArr s` ranges over the $|E'_s(a, r)|!$ permutations of $E'_s(a, r)$, with $|E'_s(a, r)| \le 14$ on `Helpers.A`).
5. **Ordinary slots $t \in \{0, \dots, 43\}$:**
   - If $t = j$, or `freeSlot = some t`, or $\neg \mathrm{Cover.Unres}\;p\;w\;u_{\mathrm{dig}}\;v_{\mathrm{dig}}\;t$, then `x.ordChoice t = .unit` and $\mathrm{ordCoeff}(x, t) := 1$.
   - If $t < j$ and $\mathrm{Unres}\;t$ (note $t$ cannot be `freeSlot` because every `freeSlot = j + 1 + f` satisfies $t_{\mathrm{free}} \ge j + 1 > j$), then `x.ordChoice t ∈ {.direct, .outer}` is occupied on $(p, w)$ ($D_t$ for `.direct`, $O_{t+1}$ for `.outer`) with $\mathrm{ordCoeff}(x, t) := 1$.
   - If $j < t \le 35$, `freeSlot ≠ some t`, and $\mathrm{Unres}\;t$: let `left_t := Wave.required q z_q u_q d_q t` and `T_t := Uniform2752InteriorBandTariff.polynomial TK q left_t`; either `x.ordChoice t = .direct` with $D_t$ occupied ($\mathrm{ordCoeff} = 1$), or `x.ordChoice t = .outer` with $O_{t+1}$ occupied ($\mathrm{ordCoeff} = 1$), or `x.ordChoice t = .earlyPoly m` where $m.1 \in (\mathrm{Sieve.Later.family}\;\mathrm{id}\;S_t\;T_t).\mathrm{filter}\;(\cdot \subseteq \mathrm{occupied}_t)$ ($S_t$ the valid depth-8 keys of slot $t$, omitting the two age-7 endpoints when $t = 35$) with
     $$\mathrm{ordCoeff}(x, t) \;:=\; \mathrm{Sieve.Later.coeff}\;\mathrm{TK.weight}\;T_t\;(\mathrm{Sieve.Later.shape}\;\mathrm{id}\;m.1)$$
     ([Uniform2752InteriorBandActual](../../src/Uniform2752InteriorBandActual.lean), line 17).
   - If $36 \le t \le 43$, `freeSlot ≠ some t`, and $\mathrm{Unres}\;t$: either occupied `.direct` ($1$), occupied `.outer` ($1$), or `x.ordChoice t = .lateTree m` where $m.1 \in \mathrm{Contacts.EndTree.forest}\;(44 - t)\;(1 - (w.\mathrm{dir}\;43).\mathrm{toNat})$ has every mark occupied on $(p, w)$ with $\mathrm{ordCoeff}(x, t) := 1$.
6. **Least site witnesses and canonical minimal noncenter guard set:**
   - `x.siteWitness` assigns to each active site of `x.largeArcs`, `x.smallSeq`, and `x.ordChoice` the least $\ell \in \mathrm{Fin}\;q$ occupying that site at its date (`Finset.min'`).
   - Define the date-44 center set explicitly as $C_{44}(a, r) := \mathrm{CentersAt}\;k\;a\;r\;44 : \mathrm{Finset}\;(\mathrm{Fin}\;q)$. By `Event.regular` on `interiorD`, `Masks.Guard` holds at date 44, so by `GuardMask.guard_select` ([Uniform2752InteriorFoldGuardMask](../../src/Uniform2752InteriorFoldGuardMask.lean), line 85) the finite nonempty family
     $$\mathcal{H}(a, r) \;:=\; \bigl(\mathrm{Finset.univ.powerset.filter}\;\lambda H : \mathrm{Finset}\;(\mathrm{Fin}\;q),\; H.\mathrm{card} \le 4 \wedge \mathrm{Disjoint}\;H\;(C_{44}(a, r)) \wedge \mathrm{GuardMask.union}\;\mathrm{end}_a\;\mathrm{end}_r\;(C_{44}(a, r).\mathrm{toList} \mathbin{++} H.\mathrm{toList}) = 15\bigr)$$
     is `Nonempty`. Order `Finset (Fin q)` linearly by **`(H.card, H.sort (· ≤ ·))`** under `Prod.Lex (· < ·) (List.Lex (· < ·))` (injective because `(H.sort (· ≤ ·)).toFinset = H`), and define $H_{\min}(a, r) \in \mathcal{H}(a, r)$ to be the unique minimum of $\mathcal{H}(a, r)$ under this linear order. Then $|H_{\min}(a, r)| \le 4$, and `Realized` requires `x.guardPerm` to be one of the $|H_{\min}(a, r)|!$ permutations of $H_{\min}(a, r)$.

Now define `mass` and `P k q : PathsAt (Desc k q) k q`:

```lean
def descMass (k : Fin 3) (q : ℕ) (x : Desc k q) (a : Bucket q) (r : Ticket) : ℚ :=
  if 4 ≤ q ∧ q ≤ 28 ∧ interiorD k q a r ∧ Helpers.A k q a r ∧ Realized x a r then
    firstCoeff x * (∏ t : Fin 44, ordCoeff x t) /
      (((∏ s : Fin 44, ((x.extraArr s).1.val.factorial : ℚ)) *
        ((x.guardPerm.1.val.factorial : ℚ))))
  else 0

def P (k : Fin 3) (q : ℕ) : PathsAt (Desc k q) k q where
  paths := if 4 ≤ q ∧ q ≤ 28 then Finset.univ else ∅
  key   := descKey
  mass  := descMass k q
  pos   := descMass_nonneg k q
  valid := descKey_valid k q
```

**Proof of `pos` (`descMass_nonneg`):** In `firstCoeff x`, every numerator factor `Sieve.Small.weight` is a cardinality cast `((part G m).card : ℚ) ≥ 0` and `denominator c_A k_A > 0` by `Sieve.Small.denominator_pos` ([Uniform2752InteriorBandListCover](../../src/Uniform2752InteriorBandListCover.lean), line 27) since $k_A = 0 \vee 8(k_A - 1) < c_A$. Every `ordCoeff x t` is either $1$ or $(v : \mathbb{Q}) / \mathrm{TK.weight} \ge 0$ ($\mathrm{TK.weight} = 2^{64} > 0$), and every factorial is $\ge 1 > 0$. Hence $0 \le \mathrm{descMass}\;k\;q\;x\;a\;r$.

**Proof of `valid` (`descKey_valid`):** Suppose $\mathrm{descMass}\;k\;q\;x\;a\;r \ne 0$. Then $4 \le q \le 28$, `interiorD k q a r`, `Helpers.A k q a r`, and `Realized x a r` hold. We need `(descKey x).Valid k q`, i.e., `x.date.val ∈ dates k x.triple ∧ adjusted k (exits9 x) ≤ q` ([Uniform2752InteriorBandPartition](../../src/Uniform2752InteriorBandPartition.lean), line 85):
1. **Exit bound (1-line `Finset.card_le_univ`):** By `Realized` item 1, for every $b \in \mathrm{Fin}\;9$, `exits9 x b = (ExitsBlock k a r (Fin.castLE (by decide) b)).card ≤ (Finset.univ : Finset (Fin q)).card = q` by `Finset.card_le_univ`. Applying `adjusted_bound` ([Uniform2752InteriorBandPartition](../../src/Uniform2752InteriorBandPartition.lean), line 60) immediately gives `adjusted k (exits9 x) ≤ q`.
2. **Date range (`j ∈ dates k x.triple`, explicit Lean theorem `triple_date_ge`):** By `InteriorFold.deepDate_spec` ([Uniform2752InteriorFoldDom](../../src/Uniform2752InteriorFoldDom.lean), line 69), $1 \le j \le 27$. For `x.triple = false`, `dates k false = Ico 1 28`, so $j \in \mathrm{dates}\;k\;\mathrm{false}$ immediately. For `x.triple = true`, `dates k true = Ico (5 - k.val) 28`, discharged by the following explicit Lean theorem from `Sieve.Large.triples`, `Near.tgt_at`, and `Helpers.site_eq`:
   ```lean
   theorem triple_date_ge (k : Fin 3) {q j : ℕ} (a : Batch.Bucket q) (r : Ticket)
       {xs : List Sieve.Large.Arc} (ht : xs ∈ Sieve.Large.triples)
       (hsub : xs.toFinset ⊆ Sieve.Large.pool (Near.frame (Event.path k r) j) (Event.tapes k a) (j + 1)) :
       5 - k.val ≤ j
   ```
   *Proof of `triple_date_ge`.*
   - Every list in `Sieve.Large.triples = {[(0,0),(1,1),(1,2)], [(1,0),(1,1),(0,1)], [(1,0),(1,1),(1,2)]}` ([Uniform2752InteriorBandTriples](../../src/Uniform2752InteriorBandTriples.lean), line 13) contains `(1, 1)`, so `(1, 1) ∈ Sieve.Large.pool (Near.frame w j) p (j + 1)` (`w := Event.path k r`, `p := Event.tapes k a`). Unfolding `Sieve.Large.pool` ([Uniform2752InteriorBandSieve](../../src/Uniform2752InteriorBandSieve.lean), line 16) and `FrameOf.marker` yields some $\ell : \mathrm{Fin}\;q$ such that at date $j + 2 = (j + 1) + 1$, `(Near.frame w j).atSite 1 (p.pos ℓ (j + 2)) 1025`.
   - Meanwhile, `Near.tgt_at w j 1` ([Uniform2752InteriorFoldNear](../../src/Uniform2752InteriorFoldNear.lean), line 82) gives `(Near.frame w j).atSite 1 (w.site (j + 2)) (Near.zc w j 1)`, where $2 \le \mathrm{Near.zc}\;w\;j\;1 < 4$ by `Near.zc_bounds w j 1` (line 57), so $\mathrm{Near.zc}\;w\;j\;1 \in \{2, 3\}$ and $1025 - \mathrm{Near.zc}\;w\;j\;1 \in \{1022, 1023\}$.
   - Taking `Near.coord_same` / unfolding `FrameOf.atSite` and `Near.frame` (`reverse := !(w.dir j)`):
     - If `w.dir j = true` (`reverse = false`), `(((p.pos ℓ (j + 2)).val : ℤ) - (w.site (j + 2)).val) % 2049 = 1025 - Near.zc w j 1 ∈ {1022, 1023}`.
     - If `w.dir j = false` (`reverse = true`), `(((w.site (j + 2)).val : ℤ) - (p.pos ℓ (j + 2)).val) % 2049 = 1025 - Near.zc w j 1 ∈ {1022, 1023}`.
   - Suppose for contradiction $j < 5 - k.\mathrm{val}$, so $j + k.\mathrm{val} \le 4$. For any ticket $x$ and $t \in \{j, j + 2\}$, `Helpers.site_eq k x t` ([Uniform2752InteriorFoldHelpers](../../src/Uniform2752InteriorFoldHelpers.lean), line 94), `Helpers.owner_lt k x` (`< 16 * 2^k.val`), and `Helpers.revN_lt t _` (`< 2^t`) bound the pre-modulo integer $N(x, t) := 2^t \cdot (\mathrm{Event.owner}\;k\;x).\mathrm{val} + \mathrm{Helpers.revN}\;t\;x.1.2.\mathrm{val} \le 2^{t + 4 + k.\mathrm{val}} - 1$. At $t = j$, $N(r, j) \le 2^8 - 1 = 255 < 2049$, so `(w.site j).val = N(r, j) ≤ 255`; at $t = j + 2$, $N(x, j + 2) \le 2^{10} - 1 = 1023 < 2049$, so `0 ≤ (p.pos ℓ (j + 2)).val ≤ 1023` and `(w.site (j + 2)).val = 4 * (w.site j).val + 2 * (w.dir j).toNat + (w.dir (j + 1)).toNat ≤ 1023` (by `w.follows` twice and `Nat.mod_eq_of_lt`).
   - Now split on `w.dir j`:
     - If `w.dir j = true`, `(w.site (j + 2)).val ≥ 2`, so `-1023 ≤ ((p.pos ℓ (j + 2)).val : ℤ) - (w.site (j + 2)).val ≤ 1023 - 2 = 1021`, whose `% 2049` lies in `[1026, 2048] ∪ [0, 1021]` — disjoint from `{1022, 1023}` (`omega`).
     - If `w.dir j = false`, `(w.site (j + 2)).val ≤ 4 * 255 + 0 + 1 = 1021`, so `-1023 ≤ ((w.site (j + 2)).val : ℤ) - (p.pos ℓ (j + 2)).val ≤ 1021 - 0 = 1021`, whose `% 2049` again lies in `[1026, 2048] ∪ [0, 1021]` — disjoint from `{1022, 1023}` (`omega`).
   Contradiction! Hence $5 - k.\mathrm{val} \le j$, and `(descKey x).Valid k q` holds. $\square$

### 2.3 Complete proof of pointwise `Covers P` and `dom`

Recall `Covers P` ([BandPort2752](BandPort2752.md) §1):

```lean
def Covers (p : ∀ k q, PathsAt (Desc k q) k q) : Prop :=
  ∀ (k : Fin 3) (i : Fin 28), 4 ≤ i.val + 1 → ∀ a r,
    interiorD k (i.val + 1) a r → Helpers.A k (i.val + 1) a r →
      1 ≤ ∑ x ∈ (p k (i.val + 1)).paths, (p k (i.val + 1)).mass x a r
```

**Theorem 2.1 (`covers_P : Covers P`).** *For every $k \in \mathrm{Fin}\;3$, $q = i.\mathrm{val} + 1 \in \{4, \dots, 28\}$, and $(a, r)$ satisfying `interiorD k q a r ∧ Helpers.A k q a r`,*

$$1 \;\le\; \sum_{x \in \mathrm{Finset.univ}} \mathrm{descMass}\;k\;q\;x\;a\;r.$$

*Proof.* Fix $(k, q, a, r)$ on $E(k, q, a, r)$. On this fixed draw:
1. **Deterministic coordinates of `Realized x a r`:** The failure date $j = \mathrm{deepDate}\;k\;a\;r \in [1, 27]$ (`deepDate_spec`), the center runs/counts/exits/unresolved masks, the canonical inclusion-minimal depth-9 arc set $A = (\mathrm{xs}_{\min}).\mathrm{toFinset}$ and branch bit `triple = decide (xs_min ∈ triples)` (`Sieve.Large.route` applied to ` ¬ Immediate p w j` from `First`), the near-endpoint sharing case `nearCase`, `freeSlot`, and `compulsoryArr` (determined by the unique retained right endpoint $(z, 2^z) \in A$, the target bits `Near.ob w j 0..z`, and the least label at $A_{j+z+1}$), the distinct extra-arrival sets $E'_s(a, r)$ ($E_s \setminus \{\ell_0\}$ at a compulsory arrival, $E_s$ elsewhere, $|E'_s| = m_s \le 14$), and the canonical minimal noncenter guard witness set $H_{\min}(a, r)$ ($|H_{\min}| = h \le 4$, via `GuardMask.guard_select`) are all **uniquely determined** by $(a, r)$. Moreover, once the first small-marker tuple and the ordinary-slot monomials are chosen, `siteWitness` (taking the least occupying helper in `Fin q` per active site) is also uniquely determined.
2. **Exact product factorization over independent draw-realized choices:** Consequently, the set $\{ x : \mathrm{Desc}\;k\;q \mid \mathrm{Realized}\;x\;a\;r \}$ is in bijection with the Cartesian product
   $$\mathcal{F}_j(a, r) \;\times\; \Bigl(\prod_{t \in \mathrm{ Fin}\;44} \mathcal{O}_t(a, r)\Bigr) \;\times\; \Bigl(\prod_{s \in \mathrm{Fin}\;44} \mathrm{Perm}(E'_s(a, r))\Bigr) \;\times\; \mathrm{Perm}(H_{\min}(a, r)),$$
   where $\mathcal{F}_j(a, r)$ is the set of realized small-marker extensions at $j$ and $\mathcal{O}_t(a, r)$ is the set of realized `OrdTerm`s at slot $t$. By `Fintype.sum_prod_type` and `Finset.mul_sum`, the total mass factors identically as
   $$\sum_{x} \mathrm{descMass}\;k\;q\;x\;a\;r \;=\; \Bigl(\sum_{q_{\mathrm{sm}} \in \mathcal{F}_j} \mathrm{firstCoeff}(q_{\mathrm{sm}})\Bigr) \cdot \Bigl(\prod_{t=0}^{43} \sum_{\tau \in \mathcal{O}_t} \mathrm{ordCoeff}(\tau)\Bigr) \cdot \Bigl(\prod_{s=0}^{43} \frac{|\mathrm{Perm}(E'_s)|}{m_s!}\Bigr) \cdot \frac{|\mathrm{Perm}(H_{\min})|}{h!}.$$
   Since $|\mathrm{Perm}(E'_s)| = m_s!$ and $|\mathrm{Perm}(H_{\min})| = h!$, the last two factors equal $1$. It remains to show each of the 45 remaining factors is $\ge 1$:
3. **First-sibling factor $\sum_{\mathcal{F}_j} \mathrm{firstCoeff} \ge 1$:**
   - If `triple = true`, $\mathcal{F}_j$ is the singleton empty extension `smallLen = 0` with `firstCoeff = 1 ≥ 1`.
   - If `triple = false`, `First` gives $\neg \mathrm{Direct}\;p\;w\;u_{\mathrm{dig}}\;v_{\mathrm{dig}}\;j$ and $\neg \mathrm{Immediate}\;p\;w\;j$, and `Event.regular` gives `Valid p w u_dig v_dig j`. Hence `Sibling w j` is `Joined p (46 - (j+1)) (j+1) f_j.site` and `¬ Visited p (j+1) f_j.site`. For each load $q \in \{4, \dots, 28\}$, the certified three-word cyclic book `InteriorFold.Books.book_q` ([Uniform2752InteriorFoldBooks](../../src/Uniform2752InteriorFoldBooks.lean) and `Uniform2752InteriorFoldBook4..28.lean`) supplies `(Wave.known p s).card ≤ K_q s` for all $1 \le s \le 43$. Applying **`Sieve.Small.physical_cover`** ([Uniform2752InteriorBandListCover](../../src/Uniform2752InteriorBandListCover.lean), line 36, which chains `Sieve.Small.demand_positive` in [Uniform2752InteriorBandSmallPhysical](../../src/Uniform2752InteriorBandSmallPhysical.lean) and `Sieve.Large.demand_bound` in [Uniform2752InteriorBandSieve](../../src/Uniform2752InteriorBandSieve.lean), line 94) to $A = (\mathrm{xs}_{\min}).\mathrm{toFinset}$ with `covered A = covered (pool f_j p (j+1))` and legal $(c_A, k_A)$ yields directly
     $$1 \;\le\; \sum_{q_{\mathrm{sm}} \in \mathrm{supported}\;k_A\;(\mathrm{occupied}\;f_j\;p\;(j+1))} \frac{\prod_{d < k_A} \mathrm{weight}(\mathrm{gaps}\;A,\;q_{\mathrm{sm}}(d))}{\mathrm{denominator}\;c_A\;k_A} \;=\; \sum_{q_{\mathrm{sm}} \in \mathcal{F}_j} \mathrm{firstCoeff}(q_{\mathrm{sm}}).$$
     (Every tuple in `supported k_A (occupied f_j p (j+1))` automatically satisfies `inside (q_sm d)` for positive-weight summands because `part G m = ∅` whenever `¬ inside m` by [Uniform2752InteriorBandSmallCells](../../src/Uniform2752InteriorBandSmallCells.lean), so dropping zero-weight non-`inside` tuples leaves the sum unchanged.)
4. **Ordinary-slot factors $\sum_{\tau \in \mathcal{O}_t} \mathrm{ordCoeff}(\tau) \ge 1$ for each $t \in \{0, \dots, 43\}$:**
   - *Case 4a ($t = j$, or `freeSlot = some t`, or $\neg \mathrm{Unres}\;t$):* $\mathcal{O}_t = \{\mathrm{.unit}\}$ with $\mathrm{ordCoeff} = 1 \ge 1$.
   - *Case 4b ($t < j$ and $\mathrm{Unres}\;t$):* Because $j$ is the **first** failure (`First p w u_dig v_dig j`), every $t < j$ satisfies `Direct p w u_dig v_dig t ∨ Immediate p w t`. With `Unres t`, **`Cover.pre_slots`** ([Uniform2752InteriorFoldCover](../../src/Uniform2752InteriorFoldCover.lean)) gives `Visited p t (siteD w t) ∨ Visited p (t+1) (siteO w t)`. Thus at least one of `.direct` or `.outer` lies in $\mathcal{O}_t$, contributing $\ge 1$ (and $2 \ge 1$ if both are occupied).
   - *Case 4c ($j < t \le 35$, `freeSlot ≠ some t`, and $\mathrm{Unres}\;t$):* If `Visited p t (siteD w t)` or `Visited p (t+1) (siteO w t)`, then `.direct` or `.outer` contributes $\ge 1$. Otherwise `¬ Visited D_t ∧ ¬ Visited O_{t+1}` holds. By **`Cover.covered_cells`** ([Uniform2752InteriorBandWaveCoverage](../../src/Uniform2752InteriorBandWaveCoverage.lean), line 32) instantiated with the load-$q$ cyclic book `Books.book_q`, the number $n = (\mathrm{occupied}_t.\mathrm{biUnion}\;\mathrm{Grid.segment}).\mathrm{card}$ of depth-8 cells blocked by outer-child markers $\mathrm{occupied}_t \subseteq S_t$ (excluding the two age-7 endpoints when $t = 35$) satisfies `left_t := Wave.required q z_q u_q d_q t ≤ n`. Together with the `decide +kernel` length check `Words.complete TK q left_t = true` (`TariffLength1..4` on `main`), **`Sieve.Later.actual_cover`** ([Uniform2752InteriorBandActual](../../src/Uniform2752InteriorBandActual.lean), line 45, wrapping `Sieve.Later.grid_cover` in [Uniform2752InteriorBandGridCover](../../src/Uniform2752InteriorBandGridCover.lean), line 12) directly proves $1 \le \sum_{m \in (\mathrm{family}\;\mathrm{id}\;S_t\;T_t).\mathrm{filter}\;(\cdot \subseteq \mathrm{occupied}_t)} \mathrm{Sieve.Later.coeff}\;\mathrm{TK.weight}\;T_t\;(\mathrm{shape}\;\mathrm{id}\;m) \le \sum_{\tau \in \mathcal{O}_t} \mathrm{ordCoeff}(\tau)$.
   - *Case 4d ($36 \le t \le 43$, `freeSlot ≠ some t`, and $\mathrm{Unres}\;t$):* Again if $D_t$ or $O_{t+1}$ is visited, `.direct` or `.outer` gives $\ge 1$. Otherwise **`Cover.late_term`** ([Uniform2752InteriorBandLatePhysical](../../src/Uniform2752InteriorBandLatePhysical.lean), line 12) applied with $b = 1 - (w.\mathrm{dir}\;43).\mathrm{toNat} \le 1$ yields an occupied term $m \in \mathrm{forest}\;(44 - t)\;b$, so `.lateTree m ∈ O_t` contributes $1 \ge 1$.

Multiplying the 45 factors $\ge 1$ gives $1 \le \sum_x \mathrm{descMass}\;k\;q\;x\;a\;r$. Finally, **`PathsAt.dom`** ([Uniform2752InteriorBandSchedule](../../src/Uniform2752InteriorBandSchedule.lean), line 34) immediately yields `dom` on `cases selected k q`:

$$1 \;\le\; \sum_{c \in \mathrm{cases}\;\mathrm{selected}\;k\;q} (P\;k\;q).\mathrm{sched}\;\mathrm{selected}\;c\;a\;r. \qquad \square$$

### 2.4 Simultaneous label distinctness and the two combinatorial properties used in J2 pricing

Every realized description $x \in \mathrm{Desc}\;k\;q$ on $E(k, q, a, r)$ automatically satisfies two structural properties that J2's pricing proof consumes:

1. **Strict OR-growth on every permutation of $H_{\min}(a, r)$:** Let $C = C_{44}(a, r)$ and $H_{\min} = \{\pi_0, \dots, \pi_{h-1}\}$. For every $r < h$, removing $\pi_r$ from $C \cup H_{\min}$ yields a proper noncenter subset $H_{\min} \setminus \{\pi_r\}$ of cardinality $h - 1 < h$. By cardinality minimality of $H_{\min}$, $\mathrm{union}(C \cup (H_{\min} \setminus \{\pi_r\})) \ne 15$, whereas $\mathrm{union}(C \cup H_{\min}) = 15$. Hence $\pi_r$ possesses at least one **private guard bit** $b_r \in \mathrm{Fin}\;4$ absent from $C$ and from every $\pi_{r'}$ ($r' \ne r$). In particular, $b_r$ is absent from $C \cup \{\pi_0, \dots, \pi_{r-1}\}$, so
   $$\mathrm{mask}(\pi_r) \mathbin{\&} \sim\mathrm{union}(C \cup \{\pi_0, \dots, \pi_{r-1}\}) \;\ne\; 0$$
   at every step $r = 0, \dots, h - 1$, in **every one** of the $h!$ permutations of $H_{\min}$ (in fact, even the stronger private-bit invariant `all(v & ~mask)` holds!).
2. **Disjointness of active contacts at the same date and at terminal dates 44–45:**
   - *Within date $s \le 43$:* At fixed date $s$, ordinary markers from slots $t = s - n$ ($2 \le n \le 9$) sit in the outer quarter $4L \lfloor z_0 / (4L) \rfloor + 3L(1 - b_t) + [0, L]$ ($L = 2^{n-2}$), pairwise disjoint across $n$ and disjoint from $\{A_s, D_s, O_s\}$ (`BandCover2752` §3). Between the first-cone markers at date $j + 1 + i$ and any post-$j$ contact (`X`, `O`, `D`, `A`), **`Near.first_X`** ([Uniform2752InteriorFoldNearXGlue](../../src/Uniform2752InteriorFoldNearXGlue.lean), line 91) and **`Near.first_O`, `Near.first_D`, `Near.first_A`, `Near.near_exclusive`** ([Uniform2752InteriorFoldNear](../../src/Uniform2752InteriorFoldNear.lean)) prove that **only** the near boundary $x = 2^i$ can collide with any later-slot contact, and that in that case `freeSlot` omits the unique colliding ordinary request (or `compulsoryArr` merges the unique colliding arrival $A_{j+i+1}$ and deletes its label from `extraArr`). Within the first cone through age 8, **`oneMark`** ([Alias29ContactsMarkDistinct](../../src/Alias29ContactsMarkDistinct.lean)) proves that distinct first markers have distinct helper labels.
   - *At terminal dates 44 and 45:* **`Near.sep44`** ([Uniform2752InteriorFoldGuardSep](../../src/Uniform2752InteriorFoldGuardSep.lean), line 118) proves that no retained $X$-marker at date 44 lies in the guard offset set $J \cup \{0\} = \{0, \pm 512, \pm 513, \pm 1024\}$ (because the two age-7 endpoints of slot 35 were omitted in Case 4c above), and **`Near.sep45`** (line 185) proves that no date-44 parent of a retained date-45 $X$-marker lies in `Forbidden` $= \{-3, \dots, 3\} \cup \{\pm 512, \pm 513, \pm 1023, \pm 1024\}$ (because at slot 43 only the far boundary is kept in `EndTree.forest 1 b`). Hence prescribing one turn bit to reach a date-45 $X$-marker never touches a center, a guard witness, $O_{44}$ ($\pm 1023$), or a recent block-10 exit at offset $\{-3, \dots, 3\}$.

---

## 3. Leaf J2 — `BandProof` Construction, Fixed `matrixKernel`, Universal `RecurTarget`, `Ends`, `MixFit`, `EntryFit`, and Whole-Fiber `pay`

This section closes every gap listed under **J2** in [WrittenCoverage2752](WrittenCoverage2752.md): it fixes the `Kernel` `f := matrixKernel` directly on `Uniform2752InteriorBandMatrix.toBlock` and `Uniform2752InteriorBandValue.value` (already compiled on `main`, eliminating `PackedMat`, `unpack`, and `cheapAdvance` completely), defines the per-band `Inputs`, finite `State`, `Program State`, and `trace : Desc k q → Program.Trace State 11`, proves `RecurTarget`, `Ends`, `MixFit (2^231)`, `EntryFit DEN_FOLD`, and `PhysicalProgram.physical_program` (`checks`), and proves the whole-fiber `pay` inequality discharging `DrawPaid P matrixKernel` and `paidSound P` ([BandPort2752](BandPort2752.md) §2).

### 3.1 Direct unpacked `matrixInputs` and fixed `matrixKernel` (reusing `Uniform2752InteriorBandMatrix` on `main`)

Use the exact constants of `Uniform2752InteriorBandCoreCheck.K` ([Uniform2752InteriorBandCoreCheck](../../src/Uniform2752InteriorBandCoreCheck.lean), line 11) and `Uniform2752InteriorBandMatrixCheck.value_eq` ([Uniform2752InteriorBandMatrixCheck](../../src/Uniform2752InteriorBandMatrixCheck.lean), line 67):

```lean
def CK : Core.Consts :=
  ⟨14, 360360, 1742594033425311077588470333440, 32, 431, 5, 16,
   14753210815153767444434454405483164890390390139623369557372971101225300985693582981174335816399764261768769100922477572364894148440883200,
   2048⟩

def MK : Matrix.Consts := ⟨2 ^ 88, 16, 32, 3963617280⟩   -- scale = CK.mass / R.MASS = 3963617280
def DEN_FOLD : ℕ := CK.mass * (2 ^ 88) ^ 4
def FRONT    : ℕ := 2 ^ 231                              -- 128 * 2 ^ 224 (wmix factor 128 * sieve scale S = 2^224)
```

For each $(k, q, c, \mathrm{prev})$ with $u = 16 \cdot 2^{k.\mathrm{val}}$ and $c = (\mathrm{triple}, e, j)$:
- Let `prices := Rates.rates RK PK (bandRateInputs k q c)` ([Uniform2752InteriorBandRates](../../src/Uniform2752InteriorBandRates.lean)).
- Let `terminalVec (g : ℕ) : Vec` compute the 5-entry strict-growth guard ceiling vector (`terminal(g, private := false)`, lines 89–98 of `Uniform2754WorkerThreeInteriorCheap.py`, pre-tabulated for all $157$ values $g \in [18, 174]$).
- For each block $b \in \{10, 9, \dots, 0\}$ (`book := if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 3`, `hi := cap u b e`, `lo := if prev = 0 then 0 else cap u b prev`), build `blockSrc k q c prev prices b : Matrix.BlockSrc` ([Uniform2752InteriorBandMatrix](../../src/Uniform2752InteriorBandMatrix.lean), line 159) from `(Core.core CK coreIn).getD []`, `Core.tail CK tailIn`, and (at $b = j / 4$) `FirstTerms.firstTerms` ([Uniform2752InteriorBandMixRows](../../src/Uniform2752InteriorBandMixRows.lean)) over the $2^{224}$-scaled 208-sample load-$q$ H-table (`[]` at $b \ne j / 4$).

Assemble `matrixInputs (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Inputs` ([Uniform2752InteriorBandProgram](../../src/Uniform2752InteriorBandProgram.lean), line 12):

```lean
def matrixInputs (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Inputs where
  den     := DEN_FOLD
  front   := 2 ^ 231
  T0      := terminalVec (prices.guard.getD 0 0)
  T4      := terminalVec (prices.guard.getD 1 0)
  blocks  := ((List.range 11).reverse).map (fun b => Matrix.toBlock MK (blockSrc k q c prev prices b))
  initial := (List.range 29).map (Boundary.binomial (16 * 2 ^ k.val) q)

/-- Fixed kernel for J2 and J3 across all 75 (k, q) pairs. -/
def matrixKernel : Kernel :=
  fun k q c prev => ((matrixInputs k q c prev).roundedValue).getD 0
```

Notice that `(matrixInputs k q c prev).roundedValue` is **definitionally** `Matrix.value MK DEN_FOLD (2 ^ 231) T0 T4 blocksSrc initial` ([Uniform2752InteriorBandMatrix](../../src/Uniform2752InteriorBandMatrix.lean), line 168). Sections 4.1–4.2 use this expression directly. A cached evaluation must preserve the whole option, including failure.

### 3.2 Universal proof of `RecurTarget` (zero per-case kernel reduction)

Recall `RecurTarget` ([Uniform2752InteriorBandTargets](../../src/Uniform2752InteriorBandTargets.lean), line 95):

```lean
def RecurTarget (den front : Nat) (T0 T4 : Vec) (blocks : List BlockIn) (initial : List Nat) : Prop :=
  ∃ x, value den front T0 T4 blocks initial = some x ∧
    ratValue den front T0 T4 blocks initial ≤ x
```

**Theorem 3.1 (`recurTarget_of_some`).** *For **all** `den front : ℕ`, `T0 T4 : Vec`, `blocks : List BlockIn`, `initial : List ℕ`, and `x : ℕ`, if `value den front T0 T4 blocks initial = some x`, then `ratValue den front T0 T4 blocks initial ≤ (x : ℚ)` (and hence `RecurTarget den front T0 T4 blocks initial` holds).*

*Proof (complete transcription specification, ~110 lines Lean, zero `decide`).*
1. **Ceiling division bound (`div_le_cdiv`):** For all `n d : ℕ`, `(n : ℚ) / (d : ℚ) ≤ (cdiv n d : ℚ)`.
   - If `d = 0`, both sides equal `0` in Lean (`(n : ℚ) / 0 = 0` and `cdiv n 0 = (n - 1) / 0 = 0`).
   - If `0 < d`, write $q_0 = (n + d - 1) / d$ and $r_0 = (n + d - 1) \bmod d < d$. Then $q_0 \cdot d + r_0 = n + d - 1$, so $n = q_0 \cdot d + r_0 - (d - 1) \le q_0 \cdot d$. Casting to `ℚ` and applying `(div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr` gives `(n : ℚ) / d ≤ q_0`.
2. **Componentwise domination invariants:** Define
   ```lean
   def QPairLe (qp : ℚ × ℚ) (np : ℕ × ℕ) : Prop :=
     0 ≤ qp.1 ∧ 0 ≤ qp.2 ∧ qp.1 ≤ (np.1 : ℚ) ∧ qp.2 ≤ (np.2 : ℚ)

   def QVecLe (qv : QVec) (nv : Vec) : Prop :=
     qv.length = nv.length ∧ ∀ h, QPairLe (qat qv h) (at0 nv h)

   def QFlagsLe (QF : QFlags) (NF : Flags) : Prop :=
     QF.map Prod.fst = NF.map Prod.fst ∧
       ∀ f, (match qlookup QF f, lookup NF f with
         | some qv, some nv => QVecLe qv nv
         | none, none       => True
         | _, _             => False)

   def QChangesLe (QZ : QChanges) (NZ : Changes) : Prop :=
     QZ.map Prod.fst = NZ.map Prod.fst ∧
       ∀ (qz : ℕ × QFlags) (nz : ℕ × Flags),
         (qz, nz) ∈ QZ.zip NZ → qz.1 = nz.1 ∧ QFlagsLe qz.2 nz.2
   ```
3. **Base step:** For any `v : Vec`, `QVecLe (qvec v) v` holds with equality and nonnegativity `Nat.cast_nonneg`. Hence `QFlagsLe [(0, qvec T0), (4, qvec T4)] [(0, T0), (4, T4)]` and `QChangesLe [] []`.
4. **Monotonicity of `qadvRow` and `qadvance`:** If `QVecLe qL nL` and `QVecLe qR nR`, then for every `e : Entry`, `0 ≤ l.1 ≤ L.1`, `0 ≤ r.1 ≤ R.1`, so `0 ≤ max l.1 r.1 ≤ max L.1 R.1` (by `max_le_max`), and multiplying by `Nat.cast_nonneg` weights `e.a, e.b, e.t, e.x, e.y, e.z` preserves `QPairLe` across the `List.foldl` in `qadvRow` / `advRow`. Mapping over `op` gives `QVecLe (qadvance op QF f) (advance op NF f)`.
5. **Monotonicity of `qscale` vs `rounded`, `qmixRow` vs `mixRow`, `qaddChange` vs `addChange`:**
   - If `QVecLe qv nv`, then for every `D : ℕ`, `QVecLe (qscale D qv) (rounded D nv)` by `div_le_cdiv` applied coordinatewise (`p.1 / D ≤ (np.1 : ℚ) / D ≤ cdiv np.1 D`).
   - In `qflagStep` vs `flagStep`, `extra` has identical keys `dz.1` (by `QChangesLe`) and `dop.1`, with `QVecLe` on every paired vector; in the `first = true` branch, `qmixRow` multiplies nonnegative pairs by `(mix.getD dv.1 0 : ℚ) ≥ 0`, preserving `QPairLe`, and `qscale (den * front)` is bounded by `rounded (den * front)` while returning `[]` changes on both sides; in the `first = false` branch, `qscale den` is bounded by `rounded den` on both the main vector and every change entry.
   - `qaddChange` and `addChange` branch on `find? (·.1 == d)`, which agrees because `QZ.map Prod.fst = NZ.map Prod.fst`, preserving `QChangesLe`.
   - Folding `qblockStep` and `blockStep` over `B.flags` and then over `blocks` yields `(qst, nst)` satisfying `QFlagsLe qst.1 nst.1` and `QChangesLe qst.2 nst.2`.
6. **Final dot product:** Since `value ... = some x`, `nst.2.isEmpty = true` and `x = (initial.zip ((lookup nst.1 0).getD [])).foldl (fun s p => s + p.1 * p.2.2) 0`. By `QFlagsLe qst.1 nst.1` at `f = 0`, `(qlookup qst.1 0).getD []` and `(lookup nst.1 0).getD []` have equal lengths and satisfy `0 ≤ qp.2 ≤ (np.2 : ℚ)` at every zipped index; multiplying by `(p.1 : ℚ) ≥ 0` and summing over `initial.zip _` yields `ratValue den front T0 T4 blocks initial ≤ (x : ℚ)`. $\square$

### 3.3 Proofs of `Ends`, `MixFit (2^231)`, and `EntryFit DEN_FOLD` on `matrixInputs`

#### 3.3.1 `Ends (16 * 2^k.val) q (matrixInputs k q c prev) physGuard`

Use **`Uniform2752InteriorBandShape.ends_of`** ([Uniform2752InteriorBandShape](../../src/Uniform2752InteriorBandShape.lean), line 106):
1. `blocks.length = 11`: immediate from `List.length_map` and `List.length_reverse` on `List.range 11`.
2. `MixRows`: at the unique block $b = j / 4$ (`10 - idx = j / 4`) with `B.first = true`, `FirstTerms.firstTerms` ([Uniform2752InteriorBandMixRows](../../src/Uniform2752InteriorBandMixRows.lean), line 56) is called with `k_c = Boundary.centers b` (`29` at $b = 0$, `7` at $b = 1$, `4` at $b \ge 2$) and `before = min (W.sizes(book)[1]) 28` (`28` at $b = 0$, `18` at $b = 1$, `12` at $b \ge 2$). At $b = 0$, `¬(29 ≤ 28)` produces `List.range 29` of length $29 = \mathrm{width}\;0$. At $1 \le b \le 10$, `centers b ≤ before` produces `(List.range (centers b)) ++ [folded_tail]` of length $\mathrm{centers}\;b + 1 = \mathrm{width}\;b$. Thus `fi.mix.length = width (10 - idx)` holds for every flag at `B.first = true`.
3. `Initial`: `(List.range 29).map (binomial u q)` has length $29$ and entry `binomial u q c` for all $c \le 28$.
4. `Terminal` (`T0` and `T4`): For flag $f \in \{0, 4\}$, let $g_f = \mathrm{prices.guard}[f / 4] \in [18, 174]$ be the upper price cap on a single selected noncenter guard label (`Rates.rates`). On any draw with $c \le 12$ centers at date 44, §2.4(1) proved that every one of the $h!$ permutations $(\pi_0, \dots, \pi_{h-1})$ of the canonical minimal noncenter guard set $H_{\min}(a, r)$ ($0 \le h \le 4$) exhibits **strict OR-growth** at every step onto union $15$, and §2.4(2) (`Near.sep44`, `Near.sep45`) proved that the 6 noncenter guard columns $J = \{\pm 512, \pm 513, \pm 1024\}$ are untouched by any retained date-44 or date-45 $X$-marker. By **`GuardMask.cnt_stages`** ([Uniform2752InteriorFoldGuardMask](../../src/Uniform2752InteriorFoldGuardMask.lean)) restricted at each noncenter step from full OR-convolution `i ||| m = z` to strict growth `i ||| m = z ∧ (m &&& ~~~i) ≠ 0` (`guard_counts(false)` in `Uniform2754WorkerThreeInteriorCheap.py`, lines 48–86, cross-checked by subset Möbius inversion in `Uniform2754WorkerThreeInteriorCheapCheck.py`, lines 28–86), the physical guard factor at entering center count $c \le 12$ satisfies
   $$\mathrm{physGuard}\;f\;c \;\le\; \sum_{h=0}^{4} \frac{N_{\mathrm{strict}}(c, h) \cdot g_f^h}{1020^{1 + c + h} \cdot h! \cdot 2048^h}.$$
   Since `terminalVec g_f` sets $v_c = \lceil (\text{RHS}) \cdot 2^{200} \rceil$ for $c < 4$, $v_4 = \max_{0 \le j \le 8} \lceil v_{4+j} / 16^j \rceil$, and marked coordinate $0$, we have `v.length = 5 = width 11`, `(v[index 11 c]).2 = 0`, and $\mathrm{physGuard}\;f\;c \cdot 2^{200} \le v_c \le 16^{c - \min(c, 4)} \cdot (v[\min(c, 4)]).1 = \mathrm{scale}\;11\;c \cdot (\mathrm{qat}(\mathrm{qvec}\;v)\;(\mathrm{index}\;11\;c)).1$.

#### 3.3.2 `MixFit (2^231)` on the first-date block $b_{\mathrm{first}} = j / 4$ and Native-GMP Per-Load H-Table Route (R2)

Define the physical first-date rate table $H_{\mathrm{phys}} : \mathbb{N} \to \mathbb{N} \to \mathbb{N} \to \mathbb{Q}$ at compressed index $c_{\mathrm{idx}} < \mathrm{width}\;b_{\mathrm{first}}$ as the maximum over physical entering counts $c \le \mathrm{before}(b_{\mathrm{first}})$ ($\mathrm{before} \in \{28, 18, 12\}$, covering all counts reachable under `Helpers.A`) with $\min(c, \mathrm{centers}\;b_{\mathrm{first}}) = c_{\mathrm{idx}}$ of the physical first-root + near-sharing price at $(f, c, d)$ ($0$ for $c_{\mathrm{idx}} \ge \mathrm{width}\;b_{\mathrm{first}}$ or $d \ge 13$). In `SieveUpperRef` ([Uniform2752InteriorBandSieveUpperRef](../../src/Uniform2752InteriorBandSieveUpperRef.lean)), every H-table entry is scaled by $S = 2^{224}$, and `FirstTerms.wmix` ([Uniform2752InteriorBandMixShape](../../src/Uniform2752InteriorBandMixShape.lean), line 31) multiplies by the extra near-sharing denominator $128 = 2^7$, giving total denominator $\mathrm{FRONT} = 128 \cdot 2^{224} = 2^{231}$. We prove $H_{\mathrm{phys}}\;f\;c_{\mathrm{idx}}\;d \le ((\mathrm{fi.mix.getD}\;c_{\mathrm{idx}}\;[]).\mathrm{getD}\;d\;0 : \mathbb{Q}) / 2^{231}$:

1. **Triple branch (`c.1 = true`):** Only the 3 complete triples (`Sieve.Large.triples`) contribute, with $k_A = 0$ small sites and remaining donor pool $r = \mathrm{prices.front}[f].\mathrm{rate}\;c\;e_{\mathrm{cap}}$. Each triple uses 3 distinct large helper labels (`oneMark`), costing at most $\binom{r}{3} \cdot 3! / 2048^3 = r(r-1)(r-2) / 2048^3$ in the $2^{224}$-scaled `wmix` input, and at age-$0$/$1$ near endpoints ($d \in \{1, 2, 7, 8\}$) `FirstTerms.exact_mix` weights `unchanged v0 xs`, `released xs i` ($2^{6-i}$, paying the oriented prefix $2^{-(i+1)}$ times $128$), and `compulsory xs i` ($2^{5-i}$, paying $2^{-(i+2)} \cdot 128$). **`FirstTerms.first_bound`** ([Uniform2752InteriorBandMixShape](../../src/Uniform2752InteriorBandMixShape.lean), line 64) gives domination at `min c (centers b) = c_idx` over $2^{231}$.
2. **Non-triple branch (`c.1 = false`) — Shared Per-Load Falling-Factorial Formula and Native-GMP Kernel Route (eliminating the $244\;\mathrm{s}$ / $6.8\;\mathrm{GB}$ per-point bottleneck):**
   Evaluating `sieveUpper` directly against `SieveBoundAll` + `SieveBinsLookup` at a single $(q, r)$ point unfolded $75{,}158{,}496$ dense list lookups across all 34 `BinsData0..33` modules simultaneously ($6.8\;\mathrm{GB}$ RAM) plus all 17 `ColData0..16` modules ($4.2\;\mathrm{MB}$ ASTs, $244\;\mathrm{s}$). Instead, we share the per-load closed-form threshold formula of `Uniform2752InteriorFrozen` / `Uniform2752InteriorGrid.py` across the 25 loads $q \in \{4, \dots, 28\}$:
   - **Conservative 208-sample table and physical dominance on rational rates without assuming `H` monotone:** On each of the 200 tuned rate intervals $[a_{\mathrm{lo}}, b_{\mathrm{hi}}]$ across $q = 4..28$, `Uniform2752InteriorGrid.table(q, False, False)` takes the coordinatewise maximum of `sieveUpper(q, b_hi)` and the **8** interior points where `sieveUpper` exceeds the band end: `(14,22), (20,20), (22,22), (24,39), (26,27), (27,55), (28,38), (28,43)` ($208$ sampled $(q, r)$ points total, at most $n \le 14$ sampled rates per load $q$, $+0$ extra ticks relative to `cs75`; in fact, evaluating only the $200$ upper endpoints $b_{\mathrm{hi}}$ already achieves the exact same $2{,}224{,}520{,}771$-tick total). For physical soundness at any rational donor rate $r_{\mathrm{rat}} \le b_{\mathrm{hi}}$ in band $[a_{\mathrm{lo}}, b_{\mathrm{hi}}]$, **`Batch.grid_item`** ([Uniform2752InteriorBandGridItem](../../src/Uniform2752InteriorBandGridItem.lean), line 24) and **`Catalog.grid_bill`** ([Uniform2752InteriorBandGridBill](../../src/Uniform2752InteriorBandGridBill.lean), line 16) freeze each profile's legal prescribed small-marker count $k_A$ from the upper endpoint $b_{\mathrm{hi}}$ **before** naming outgoing heads: feasibility on $(m, c)$ and $k_A \le q - m$ are independent of $r_{\mathrm{rat}}$, and for fixed $k_A$ the falling product $\prod_{j < m + k_A} \max(r_{\mathrm{rat}} - j, 0)$ is weakly increasing in rational $r_{\mathrm{rat}} \le b_{\mathrm{hi}}$. Thus `sieveUpper(q, b_hi)` (and a fortiori its coordinatewise maximum with any interior sample of $[a_{\mathrm{lo}}, b_{\mathrm{hi}}]$) dominates the $2^{224}$-scaled physical `Prices.bill` on $[a_{\mathrm{lo}}, b_{\mathrm{hi}}]$ via `SieveBoundAll.extra0_le .. extra20_le` (`extraRef = 0` by `rfl` on the empty columns $c \in \{8, 15, 16\}$), `SieveBinsLookup.bins_eq`, `Ref.paid_row` ([Uniform2752InteriorBandBinsPaid](../../src/Uniform2752InteriorBandBinsPaid.lean), line 28), and `Ref.Prices.paid` ([Uniform2752InteriorBandMixMass](../../src/Uniform2752InteriorBandMixMass.lean), line 48).
   - **Closed-form marker thresholds and single-ratio levels per $(q, i)$:** Let $B = 2048$, $S = 2^{224}$, $d = \max(1, 104 g)$, and $F_t(r) = \prod_{j < t} (r - j)$ ($0$ for $t > r$). Discard infeasible profiles ($m > q$ or $c > 8(q - m)$); put $K = \lceil \max(c, 0) / 8 \rceil \le q - m$. For $0 \le j < K$, `SieveUpperRef.smallLoop` stops at stage $j$ iff $r \ge U_j$, where $U_j := 61$ for $g = 0$ and
     $$U_j \;:=\; m + j + \mathrm{cdiv}\bigl(B (c - 8j) d,\; 12 g \max(d, 1024(j + 1))\bigr) \qquad (g > 0),$$
     with $U_K := 0$. Inducting on $k = 0, \dots, K$ with running exclusive upper bound $M_k = \min(\{61\} \cup \{U_j \mid j < k\})$ partitions the sampled rates into disjoint active intervals $U_k \le r < M_k$ (restricted to $r \ge m + k$). On active $(i, k, l)$ ($l = h - i$ for $i \le h < 7 \wedge h \le i + k$; at $h = 7$, the first $l \in [\max(0, 7 - i), k]$ with $l = k \vee (i + l + 1)(k - l) 1024 \le (l + 1) d$), multiplying the $k$ steps of `smallLoop` and $l$ level ratios before rounding gives
     $$V_l(r) \;=\; \mathrm{cdiv}\bigl(A \cdot F_{m+k}(r),\; Z\bigr), \qquad A := S (12 g)^k \binom{i+l}{l} F_l(k) 1024^l,\quad Z := B^{m+k} \Bigl(\prod_{j < k} (c - 8j)\Bigr) d^l.$$
   - **Scalar maxima and additive packing**
     One implementation uses scalar comparisons through the maximum and packs at the weighted sum. The kernel also has direct reductions for bitwise operations on closed naturals (§4.1). Choosing between the two implementations requires a measurement on the target shard.
     1. *Unpacked `List Nat` (length $n \le 14$) through level evaluation (`C`) and maxima (`M`):* Because the active $k$-intervals $U_k \le r < M_k$ **partition** the $n \le 14$ sampled rates of load $q$, each rate $r$ falls into **at most one** $k$ per $(i, m, g, c, h)$. Evaluate `cdiv (A * F_{m+k}(r)) Z` directly on only the rates $r$ in the active slice (`1` multiplication, one addition and one division per active lane — **no fixed-point reciprocal `floor(2^s A / Z)`, no `gcd`, no `bitLength`, no 10-shift precision search `T`, and no masks**!). Every lane-wise maximum (`M`, $558{,}009$ calls across all 25 loads) is `zipMax : List ℕ → List ℕ → List ℕ` ($\le 14$ native `Nat.ble` comparisons on naturals below $2^{224}$).
     2. *Pre-merged $(q, r)$-independent short weights + single downward long sweep:* Pre-merge `(ChOf col).flatMap (·.2.2.2.wl)` **once globally** in `Uniform2752InteriorBandSieveColWeights.lean` ($40{,}945$ leaves $\to 32{,}429$ `(i, group_id, col, w)` entries over $3{,}100$ profiles / $15{,}582$ groups, severing all per-load checks from the $4.2\;\mathrm{MB}$ `ColData0..16` ASTs). For the long sum, sweep `profilesFor` and `BinsData0..28` ($33{,}900$ low rows, $156{,}364$ sparse column weights) once in descending gap order per $(i, m, \eta)$.
     3. *Base-$D$ Horner packing ($D := 2^{448}$) for weighted sums (`U`) and `divMod` unpacking for payment (`P`):* Once each `bestAt` row vector or short-group max vector $v = [v_0, \dots, v_{n-1}]$ ($v_j < 2^{224}$) is finalized ($\le 250{,}000$ vectors across all 25 loads), pack it into one `Nat` via `v.foldr (fun x acc => x + D * acc) 0` ($\le 14$ native GMP `Nat.mul` + `Nat.add`, zero `<<<`). Since aggregate weights have bit-length $\le 220$, $224 + 220 = 444 < 448$ has zero inter-lane carry, so every one of the $3{,}642{,}909$ sparse column updates `acc + w * packed_v` (`U`) executes as **1 native GMP `Nat.mul` + 1 native GMP `Nat.add`** on $\le 6{,}272$-bit integers. At the $26{,}032$ payment vectors (`P`), unpack base $D = 2^{448}$ via $n$ native `% D` and `/ D` calls (`zero >>>`, `zero &&&`) and apply `cdiv · (91 * 26 ^ i)`.
   - **Arithmetic counts from replay of 208 samples across 25 loads**

     | Stage | Global invocations | Arithmetic operations | Operations at q=28 |
     |---|---:|---:|---:|
     | Level ceilings on active rate slices | 664,197 slices, 4,056,921 scalar ceilings | 12,170,763 | 1,709,403 |
     | Scalar maximum comparisons | 558,009 vector maxima | 6,733,879 | 814,944 |
     | Horner packing before weighting | 636,028 vectors, 7,566,674 digits | 15,133,348 | 1,871,662 |
     | Sparse weighted updates | 3,642,909 updates | 7,285,818 | 765,260 |
     | Payment with digit extraction and repacking | 26,032 vectors, 264,400 digits | 1,612,432 | 115,972 |
     | **Arithmetic subtotal** | **25 loads** | **42,936,240** | **5,277,241** |

     These counts charge three operations per scalar ceiling using a shared denominator minus one, one per maximum comparison, two per packed digit and weighted update, and six per payment digit plus one per payment vector. They exclude setup, guards, lookup, final suffix additions, final extraction and kernel reduction overhead. Keep the term bound and also check each emitted scalar is below 2^224 before packing. Benchmark the transcribed shards to establish time and memory.

   - **Runtime guard `A ≤ S * Z` and 16-bit split-share handoff interface ($\lambda \in \{1, 257/256\}$, [InteriorLoadBound2752](InteriorLoadBound2752.md) §4 & [InteriorHandoff2752](InteriorHandoff2752.md)):**
     Note that $A \le S \cdot Z$ holds on all certificate data (keeping `A ≤ S * Z` as an explicit runtime boolean guard in the evaluator when using fixed-width lanes, since abstractly $m = 0, i \ge 1$ is not bounded without the data table). Moreover, the band evaluator `matrixInputs` consumes **only** the fixed shared literal table `sharedH q r_end firstClass z` ($200$ tuned band upper endpoints $r_{\mathrm{end}} \in \mathrm{endpoints}(q)$, $f_{\mathrm{cls}} \in \mathrm{Fin}\;3$, $z \in \mathrm{Fin}\;7$, storing the conservative 208-sample coordinatewise maxima of `Uniform2752InteriorGrid.table(q, False, False)`): expanding each band $[a_{\mathrm{lo}}, r_{\mathrm{end}}]$ to `(r, [sharedH q r_end firstClass 0, ..., sharedH q r_end firstClass 6])` for $r \in [a_{\mathrm{lo}}, r_{\mathrm{end}}]$ feeds `FirstTerms.firstTerms` directly. Under the 16-bit split-share handoff ([InteriorHandoff2752](InteriorHandoff2752.md), $D = 65535$, $t_s = \lceil D N_s / (d_s H) \rceil$ checked locally via $D N_s \le t_s d_s H$, $K \le 256$ simultaneous addends), the per-load H-table modules prove the uniform interface inequality
     $$\mathrm{refH}\;q\;r_{\mathrm{end}}\;f_{\mathrm{cls}}\;z \;\le\; \lambda \cdot \mathrm{sharedH}\;q\;r_{\mathrm{end}}\;f_{\mathrm{cls}}\;z \qquad \Bigl(\lambda = \frac{257}{256},\;\text{or }\lambda = 1\text{ without share splitting}\Bigr)$$
     for every $q \in \{4, \dots, 28\}$, $r_{\mathrm{end}} \in \mathrm{endpoints}(q)$, $f_{\mathrm{cls}} \in \mathrm{Fin}\;3$, and $z \in \mathrm{Fin}\;7$. Because `FirstTerms.wmix` (`unchanged`, `released`, `compulsory` in [Uniform2752InteriorBandMixShape](../../src/Uniform2752InteriorBandMixShape.lean), lines 9–14) is nonnegative-linear in the 7 sieve coordinates (and on `c.1 = true`, $1 \le \lambda$), defining $H_{\mathrm{lit}}$ from the **unchanged** literal table `sharedH` satisfies **`MixFit (2^231) blocks H_lit`** directly via **`FirstTerms.first_bound`**, while the physical first-date rate satisfies
     $$H_{\mathrm{phys}}\;f\;c_{\mathrm{idx}}\;d \;\le\; \lambda \cdot H_{\mathrm{lit}}\;f\;c_{\mathrm{idx}}\;d$$
     for all $f, c_{\mathrm{idx}}, d$! Section 3.4(3–4) applies $1 / \lambda$ once at the unique first block $b_{\mathrm{first}} = j / 4$ (`PhysicalDate.first` and `pathW`) without altering a single band shard or `cs75`.

#### 3.3.3 EntryFit and simultaneous side bounds

Use the unpacked matrix and DEN_FOLD = CK.mass · (2^88)^4.
Index a physical pair by block b, flag, local operation, compressed
incoming and outgoing counts and the Boolean matrix tag. Sum over all
actual counts in those two compression classes, including the scale
ratio in §3.4 below. Sum the plain operation just once even if several
carried codes use it. Likewise leave out the first-choice rate and the
incoming tag. They do not index the physical row. Each individual
source uses a subset of these nonnegative terms. Split this sum into
two components by the original unresolved mask as follows.

* Before block 9 the left component is exactly the quiet mask,
  required M. A mask with the freed bit added is still on the right.
  Clearing that bit changes the cost lookup only. The freed date
  follows j, so its bit is distinct from the required bit. Consequently
  the cost at the quiet mask is unchanged. In blocks 9 and 10 put the
  total on the left. This proves the split used by Matrix.splitWith.
* Below the entering threshold with fewer than five extra arrivals,
  use the joint mask law of §3.4. The four fees are evaluated at the
  actual entering or surviving count according to the side of j in
  time. A cleared bit or the required slot costs one. Multiply by the
  outgoing scale and MK.scale as in coreParts. The incoming scale is
  one here. The two sums are bounded respectively by the two core
  entries at this tag after division by DEN_FOLD.
* For all other terms first fix the entering count c, survivor count h,
  m extra arrivals and the forced indicator r. Before imposing masks,
  the turn numerator is the coefficient of X^h in

      (15+X)^c · ∏forced (16−z_i+z_i X)
        · (Σ_{i supported} (16−z_i+z_i X))^m,   z_i = 2·2^i.

  An entering run needs four matching turns. A run arriving on turn i
  needs only 3−i further matches. This gives the polynomial with
  denominator 16^(c+m+r). For each such choice of turns, let p and p'
  be the retained probabilities of left and right masks. Their events
  are disjoint, so p+p'≤1. Every slot product on either side is at most
  cap/(2^88)^4 with cap the product of the four maxima of fee and unit.
  Thus the **sum** of the two weighted contributions uses that cap
  once. Dropping incompatible masks only decreases it. Sum over turns
  now. Use the common arrival maximum with deduction 32·min(c,K)
  instead of 32c, where K is the incoming threshold. This only raises
  the nonnegative price. With the arrival divisor of §3.4 and the
  boundary ratio this is exactly the upper expression of tailCell and
  tailParts, including each supported day in the powered sum.
  Use tailExact to clear the scale divisor.

Gather adds by compressed destination and tag. The two individual core
bounds and the one joint tail bound imply Fits by fits_of_overflow.
Missing entries have zero supported mass. This also proves the
componentwise bound for each smaller physical step, since all its
terms were included in the physical pair.

### 3.4 Physical program and whole-fiber payment

#### 1. Program and trace

Fix a selected case (triple, endpoint, j) at load q from 4 through 28 and width u = 16·2^k. Write a = 4b for the start of block b, F = ⌊j/4⌋ for the first block and prev for the previous band threshold. A state has layer in Fin 12, change in Fin 13, flag in Fin 8, count in Fin 29 and one Boolean exceeded. This gives 72,384 states. Read blocks[10−b] at forward step b. A description x gives twelve vertices as follows.

* Use the layer number b and actual number c_b of centers at date 4b. Start with flag, change and exceeded zero. For b below 9 the side bit is one exactly when the unresolved mask differs from the quiet mask (the bit of j in F, zero elsewhere). Use zero in blocks 9 and 10. Set the next flag to twice the current flag plus this bit, modulo eight. Even a released unresolved slot participates in this update. Two final zero bits give flag 0 or 4.
* On every destination store the matrix tag. With e=c+m+r−h exits set the bit iff lo=0 or e>lo. Read that bit in prog.mark for all eleven blocks. For b<9 this includes every mark required by exitMarks. For prev=0 all eleven lo values vanish, including in the last two blocks. For positive prev the last two blocks have lo=hi and every admitted exit is at most hi. The last two side bits remain zero in either case. They control the flag, independently of the admission tag.
* The near choice has code zero for unchanged, 1+f for release or 7+z for compulsory arrival, with f,z from 0 through 5. The latter two affect slot j+1+f or j+1+z. If the affected block T is later than F, carry the code at vertices F < b ≤ T and zero elsewhere. A change inside F is consumed there. The ordinary forward operation in T has incoming code d and outgoing zero. In [ChangeSource.localOp](../../src/Uniform2752InteriorBandChangeCases.lean) its continuation is V. A waiting code uses old with plain operation, and zero uses plain. All changes finish before vertex 11.

Take trace x to be vertex zero followed by the eleven destinations. Set prog.count to the state count. Give mass binomial(u,q,c) = choose(q,c)·(u−1)^(q−c) to layer zero with count c ≤ q and other fields zero, and zero elsewhere. Thus summing initial mass at fixed count gives exactly the required binomial, including the zero cases above q.

Define final(s) to mean layer 11, change zero, flag 0 or 4, either admission bit and count ≤ 12. Give final states guard 2^200 times the strict physical terminal function of their flag and count. Give other states guard zero. Project to (change,flag,count) at b below 11 and on final states at b = 11. Use (0,0,0) for every other state at b = 11. A realized description ends with at most 12 centers by the permanent tests. Use the structural predicate even when a valid guard value is zero. This proves the unconditional terminal test for inactive states by nonnegativity at (0,0). There are 52 structurally valid final states.

For each flag the local keys are the two disjoint lists d and 6+d for supported offsets 1≤d≤6 in the block containing j+d. Each key belongs to exactly one block. The constructed flag list contains each allowed flag once. Induct backwards from the empty pending list at vertex 11. At an ordinary block the pending keys from later dates are disjoint from the local keys. addChange inserts a new key once and extends its flag list at subsequent flags. Thus old and local keys together with the disjoint key zero give the required Nodup. The first block clears the pending list after using all alternatives. Blocks before F have no local keys and propagate the empty list. This also proves the lookup needed for the continuation. Plain uses zero, old d uses the entry W at d, and local d uses the plain continuation V at zero. Retain nonzero weights only for the specified successor code with flagsAt equal to that W or V and successor flag (2f+side) mod 8. The construction just proved includes every realized continuation. These are precisely the two parts of PhysicalStep.link.

#### 2. Physical dates and scaling

Use raw nonnegative block weights of §3.4 below, summed over the local data giving the prescribed source and destination. Restrict each summand to consecutive layers b,b+1, supported changes, flags and counts bounded by before at each layer, correct side bit and exceeded update, and final(s') on the last transition. A destination removed by that last test had zero terminal factor. The restriction can only reduce either side cost and guarantees the original flag and continuation on every nonzero link at b = 10. Outside support use zero. For each active row write S = Boundary.scale b c_b = 16^max(0,c_b−centers b), where centers is 29, 7, then 4.

Use λ = 1 for exact first rates or 257/256 for the rounded envelope. Define prog_λ by dividing the raw program's outgoing weights at F alone by λ. Apply [physical_program](../../src/Uniform2752InteriorBandPhysicalProgram.lean) with Ends, EntryFit and MixFit from §3.3 and the projected address above.

* A zero row uses PhysicalDate.inactive. At an ordinary active row use its change source and the raw summand divided by S. The link follows from the forward change and flag rules. The cost bound is proved in the assembly below.
* At F the incoming change is zero. Group the raw sum by alternatives, with rate equal to the near prefix weight times the first fee, and zero off support. Use the grouped physical envelope per alternative from §3.3, so rate ≤ λ·H_lit at the given flag and compressed count. Use rate/λ in PhysicalDate.first and the remaining raw step divided by S for each alternative. The mixture is linear in its rates. Its upper comparison thus applies to prog_λ with the original H_lit. Do not divide the separate physical steps by λ.

The unchanged initial, terminal and entry facts now give Checked with the two continuation channels. The product pathW has exactly one factor at F, so the raw product is λ times the scaled product, including paths of zero weight.

#### 3. Fiber and independent coordinates

Fix a trace τ. Sum over all selected members with trace τ *before* bounding. Write price(x) for the double average of its mass. Our raw target is

    u^q · 2^200 · Σ_{x in the fiber} price(x)
        ≤ prog.init(s₀) · pathW(prog.w,0,τ) · prog.guard(s₁₁).

Empty fibers are immediate. For other fibers exchange the finite sum with both averages. The key exits are the adjusted physical exits. For b<9 and positive prev the lower test uses prev + extra k b. At prev=0 the destination is marked even at zero exits. Thus every implication of exitMarks holds on selected descriptions. Consequently [Program.trace_pay](../../src/Uniform2752InteriorBandTracePay.lean) will convert the product estimate to charge. This also handles unmarked traces without assigning them a positive fee.

Use Law.avg_draw and Law.avg_bucket_draw to expose independent Core, Vector11, Column and unused coordinates for target and helpers. Drop the unused coordinates by summation. At fixed cores keep precisely the path, role, position, contact and run predicates of §2, including the named near choice and date-44 parents of date-45 sites. Keep all mask tests on the vectors and the last-bit and minimal-guard tests on columns. The two latter averages factor at fixed cores. Near.sep45 puts the distinct active date-45 labels outside the centers and all guard offsets. Each requested last bit gives one factor 1/2. Pair it with its date-44 parent probability to obtain one full date-45 site probability.

For the guard expand its minimum set of h ≤ 4 helpers into injections of h ordered labels with weight 1/h!. Relax the selection test to the strict supply test on those coordinates, retaining all required minimality tests on the chosen tuple. Drop constraints on unused columns before summing them. For each ordered offset tuple Δ from J = {±512, ±513, ±1024} retain the corresponding position prescriptions in the core sum. On column coordinates only the target, c₁₁ centers and h distinct offset labels remain. Subtracting the target position translates its two successor levels by twice and four times that shift modulo 2049. These translations are bijections and preserve the supply test. The column factor for this tuple is therefore

    N_strict(c₁₁,h;Δ) / (1020^(1+c₁₁+h) · h!).

Bilinearity of strictConv distributes the h offset sums, giving N_strict(c₁₁,h) after summing Δ. Count ordered labels even for repeated offsets. The factor (g_flag/2048)^h comes from pricing the prescribed sites below. With 2^200 these terms sum to exactly the strict guard defined above.

At fixed boundary trace refine the fiber by the near alternative, run identities and shapes, ordered extra-arrival days, guard tuple and exact masks. These refinements are summation indices. They do not condition the remaining terms to have probability one. For instance one entering run survives all four turns with joint weight 1/16 even though conditioning on its survival would give probability one.

For the core at a fixed block and fixed target word, test each subset of missed slots. Count one entering draw per incoming center and one arriving draw per extra or compulsory arrival. A draw consists of a rank and four bits. Pad unused bits by summing them out. At fixed subset and survivor count, products of the entering polynomial, the forced polynomial if present and the m-th power of the sum of supported arrival polynomials count precisely these choices. Summing over the common target rank gives denominator N·(16N)^(c+m+r) with block radix N. This is Core.pack and Core.masks. Invert the subset counts before applying inequalities to recover nonnegative exact masks. Include the divisor (2·2048)^m m! exactly once as detailed below. In the tail keep the two mask probabilities until applying their joint bound in §3.3.3. Every such sum still carries its original turn probabilities.

#### 4. Core sum and the order used to bound it

##### Initial and first factors

Fix the mask tuple, center counts, exit counts, extra arrival counts, run shapes, guard offsets and selected monomials. Each block has c' = c + m + r − exits with exits ≤ c + m + r. Sum over the initial center set. The multiplier u^q leaves choose(q,c₀)·(u−1)^(q−c₀) and independent uniform noncenter owners outside the target owner.

For the first choice keep the physical alternative even when two choices have identical boundary traces. For instance j=1 and release at 2 give the same code zero at both boundaries as the plain choice. First obtain the bounds uniformly for each compatible target route and then sum over the fair oriented target prefixes. For a near marker of age z, the first one after f zeroes (0≤f≤z) releases j+1+f with weight 2^(−f−1). If all z+1 bits are zero, the two possible helper turns each have joint weight 2^(−z−2). One gives an immediate exit with unchanged operation, the other forces the arrival at j+1+z. The latter uses the existing marker label and pays its prescribed bit once. With v₀ the no-near term and x_z the near terms, the aggregate coefficients are

    unchanged = v₀ + Σ_z x_z / 2^(z+2),
    release f = Σ_{z≥f} x_z / 2^(f+1),
    forced z = x_z / 2^(z+2).

These are FirstTerms.exact_mix after multiplying by 128. Within each age their weights sum to one. At F sum over all alternatives with the fixed destination, including plain and same-block operations with zero output code. Later operations are identified by the carried key until its local block. This is the only place the alternatives are mixed. No probability of a target prefix has been charged after conditioning on the whole target.

Use the unresolved slots before j, the first root j, and the unresolved slots after j except the released one. Adjoin the extra arrival sites and ordered guard sites.

Expand each positive transition **before** selecting any matching. With B=2048, a previous prescription at lag d>0 has possible positions in a consecutive interval of length 2^d modulo 2049. At d≥11 each residue occurs at most 2^(d−11) times. At smaller d each reachable position occurs once. Thus keep the basic summand at most 1/B on every reachable reuse and add (2^(11−d)−1)/B only for reachable d≤10. In particular at lag 11 there may be a basic contribution of 1/B even with zero excess. At lag 10 the two summands together give 2/B. An unused outside label instead has the fresh bound below. Ties with the same label are forbidden by §2 apart from an already identified single prescription.

Distribute the product over all these choices. Only the excess summand from a marker selects an edge. Its tail must be the last prescription of that label at the head. A root-free run exit contributes its excess to extra, leaving its basic summand at the nonhead. Include a separate immediate exit in this latter account, reserving the extra unit from the first allowance of [Interior §3](Uniform2754WorkerThreeInterior.md). It cannot also supply a marker edge from the same occurrence. Preserve all constraints on the original labels at this expansion. Dropping the last-record test before choosing edges could count more than one successor per donor.

The selected edges define a configuration. Each tail is used at most once, each head has at most one predecessor, and the chosen monomials specify exactly the occupied root sites. From an ordinary donor root to an ordinary head the separation bound gives a date difference at least ten, while a root spans at most nine turns. Thus a successor root has strictly greater slot by order_of_lags. By the same separation a non-guard transport to an arrival respects the date order. Guard heads are terminal and the separate guard compatibility argument of BandCover applies. This gives model.ok. Pull the chosen edge factors into model.excess, keeping equality of the two labels as a constraint. For fixed configuration label assignment recovers all named sites. Keep the original multiplicities for ordered arrivals and guard injections.

##### A prefix-measurable enumeration

Fix run identities by initial label or by arrival site, recording continuation, exit and survival, without assigning the free arrival labels. Include the compulsory contact in its physical date block. Run membership at a boundary is now determined by these fixed identities and the labels of preceding arrivals.

1. Sort all non-guard sites together by physical date. Break ties by the prescribed arrival order and by a.rank within first markers, completing the order by fixed identifiers. Keep different identifiers even on a tie. In each block of dates [a,a+4), apply the stable partition [BandOrder.reorder](../../src/Uniform2752InteriorBandOrder.lean). Move exactly ordinary contacts whose slot t satisfies j < t and a ≤ t < a+4 and whose date lies in this block to its end. Keep dates 44 and 45 in order and put the terminal guards last. This is a permutation of the configuration sites independent of the labels. It defines site by indexing that list.
2. Decorate with a compatible assignment to check the permutation. For a crossing on a tie, separation gives distinct labels. For a later crossed contact its date exceeds the earlier date by at most three and lies within three turns of the moved slot. The common frame from BandCover gives Framed.distinct, including crossings of first markers and arrivals. The theorem block_order therefore preserves each label's filtered list and its last record. The root-to-destination date separation is at least ten for ordinary heads. An edge of shorter site lag still preserves order because both endpoints have the same label. In particular no positive edge reverses. The separate terminal guard order is unchanged, using separation at date 44 and Near.sep45. First markers stay in rank order even when other sites interleave them.
3. For each prefix and proposed label put w equal to zero if the extension admits no compatible complete prescription of this configuration and fixed run data. This existential test uses only the prefix. No renormalization occurs. If the empty prefix has no completion take all weights zero. Otherwise every nonempty positive prefix has a completion by the preceding extension test. On each compatible complete prescription every retained product is unchanged. Even configurations with no witnesses therefore define an order.
4. On a feasible extension use the equality indicator at a matched head, whose predecessor is already named. At a nonhead use the bound from the fresh and run-exit terms for that label. These are nonnegative majorants of summands in the per-label expansion, without conditioning on future completion. The previous label occurrences, active runs and relevant exits are known from the fixed data and prefix. Sum extra exit allowances over the recorded exits as in the site bill. Thus summing complete expanded products is bounded by Assignment.amount. The weight of the order at each index is priced by model.basic, so Assignment.charge holds by construction.

##### StepBound and exclusion sets

At heads the single permitted label has weight at most one. At a nonhead with u·2^s ≤ 1024, equivalently s ≤ 6−k, initial separation and the short-exit exclusion give zero available hit mass. Use the zero instance of the single-label bound. For all remaining nonheads take B = 2048 and the rational value

    L = value (Rates.basic u q s)
      = max(q, q · 2048 · (ceil(u n / 2049) − floor(n / 2049)) / ((u−1)n)),  n = 2^s.

[Fresh.basic_max and fresh_cap](../../src/Uniform2752InteriorBandFreshBasic.lean) give L ≥ q and the single-label numerator bound L/q. This counts the union of all owner intervals less the excluded owner's interval. In [Scaled](../../src/Uniform2752InteriorBandLabels.lean) use base in numerator units, zero on excluded labels, extra with sum bounded by bill.exits, and d = bill.deduct. The resulting bound is (max(L−d,0)+bill.exits)/2048. Zeroing impossible extensions preserves each pointwise upper bound.

Here is the bound on extra at a fixed feasible prefix. Record each released run on its already named label, including its exit turn, and use zero if it is no longer the last record. By the nine-turn displacement bound in [BandCover](BandCover2752.md), at an ordinary destination s only lag ten can contribute. Its exit turn is s−11, so there are at most e such records, plus two at width 16 when 11≤s≤14. Each costs at most one numerator unit. For a guard at 44 only lags nine and ten can contribute. Their turns 34 and 33 lie in one block with at most e exits altogether, so the total is at most 3e. A separate immediate exit contributes at most one at s−j in 12…13 for triples or 12…17 otherwise. Lag nine at the guard would require 44−j≤16, impossible. Assign this last unit to bill.exits on the indicated dates and use only the remaining first allowance for the marker estimate. Their sum is the unchanged allowance in Rates. This proves the sum bound on extra without maximizing each label over a different completion. At a prefix without a completion use the zero step directly. At a feasible prefix the same label exclusions apply to all tested extensions. Use zero deduction on unsupported sites, and truncate deductions to the basic numerator on vacuous cases, so Bill.fits holds.

In each case the exclusion set is determined by the prefix. To justify exclusion take a completion of the particular extension being tested. Use [the exclusion lemmas](../../src/Uniform2752InteriorBandExclusion.lean) as follows.

* At an extra arrival omit the entering centers and the earlier extra arrivals in that block. They are distinct by the displacement and tie arguments. Arrival number l, counted from zero, therefore excludes c+l. At a pre-first direct or outer request the slot block's entering center labels are known. Its date is t or t+1, at most a+4. Apply Ordinary.excludes from a.
* At a first marker the earlier first labels are distinct and their number is its rank. Through a+10 exclude all entering centers too. Later through a+12 exclude the entering survivors through a+4. The fixed exit bound e leaves at least max(c−e,0) of these. The same exclusion applied at each earlier marker gives disjointness. Use first_exclusion with the first-marker freshness and rank facts from §2.
* At a post-first ordinary site, the slot block's ending labels are known. Every arrival of that block precedes it, either because its date is later than the block or by the stable partition. If s ≥ a+4 use Ordinary.excludes from a+4 since s ≤ a+12. Otherwise each ending label centered by s has a center date between a and s. Each remaining ending label has an arrival contact at r in [s,a+3]. Use tie separation for r=s, including a compulsory arrival, and the crossing frame for r>s. These are exactly the alternatives of ending_exclusion. Thus exclude all c' ending labels without using a future center as a past one.
* At terminal guards take the empty exclusion set since the deduction is zero. For flag 4i the guard row uses 4i+3 at date 44 in Rates.finish. The ceiling comparison follows from rates_of_cert, also packaged as [Cert.terminal](../../src/Uniform2752InteriorBandFinishRate.lean). It is an upper bound. For date 45 use the whole 45-step rate after pairing its last bit once.

##### Assembly

Apply Assignment.compare. For live sites [physical_bill](../../src/Uniform2752InteriorBandPhysicalBill.lean) with the directional certificates pays the fresh, exit, first and transport terms. Apply the ordinary slot comparisons for pre-first direct/outer, priced_sel through 35 and complete on the end tree. Use Encoded.grid_sweep in the nontriple case and Frame.sweep with Direct.Payment in the triple case. This bounds the sum by the product of discounted ordinary slot fees, one first fee, the extra-arrival site fees and (g_flag/2048)^h.

For m extra arrivals the site fees include 2048^(−m). Extract the m required independent incoming bits once and divide the ordered sum by m!. Sorting dates leaves exactly the permutations within ties, giving the original per-date factorials. Equivalently use [Arrival.divisor](../../src/Uniform2752InteriorBandArrivalLaw.lean) = (2·2048)^m m! on the numerators, with law_bound for a distinguished extra and compulsory when already in the law. For m=0 take the empty product. Never halve L. The compulsory bit remains in the near mixture.

At fixed neighboring states sum the local terms over compatible mask, arrival and exit counts and the local choices of runs. Multiply the word bound above by the four slot factors (unit at j and at a released slot), the arrival factor and, only at F, the first fee with its prefix probability. This defines the raw weights of §2. Take the sum over changes giving the same transition. Removing residual cross-block restrictions after the label comparison only enlarges a nonnegative sum. Finite distributivity over the eleven blocks gives the path product. Restore the ordered guard sum above and the initial binomial to obtain the raw target.

For the local PhysicalStep.cost comparison, group by side, compressed destination index and mark. Write K and K' for the incoming and outgoing compression thresholds. The multiplier for the side cost is

    16^max(0,c'−K') / 16^max(0,c−K).

Below K with m < 5 this is the core row's outgoing factor. Below K with m ≥ 5 the denominator is still one and the tail estimate applies. At and above K use the full ratio with the tail estimate for every m. The unmarked and marked sums use the same restrictions as the physical row. This accounts for both scales exactly once. The program's raw weights contain no extra Boundary.scale.

#### 5. Lean interface and replay

Divide the fiber bound by λ and use Program.trace_pay for prog_λ with fee price(x)·u^q·2^200/λ. Use [BandProof.bound](../../src/Uniform2752InteriorBandProgramSound.lean) at price/λ with the existing recurrent and evaluation hypotheses. Multiply back by λ on the rational sum. For λ > 1 the conclusion is the scaled comparison avg(sched) ≤ λ·kernelCost. The unscaled cost premise of sound_of_programs does not follow from price/λ alone. Restore λ once before final rounding as in [InteriorHandoff](InteriorHandoff2752.md).

The exact total is 2224520771 ticks. The 257/256 envelope rounded up once gives 2233210306, leaving 6023742 below 2239234048. This revision supersedes the state and payment construction in InteriorJointClosureFix2752, including its restriction to 26 terminal states.

Run `python3 -IB docs/reduction/scripts/InteriorBandChecksPay2752.py` from the repository root. It checks all states, change paths, ordinary date ranges and order inversions, the live rate bounds, arrival divisors and single-scaling arithmetic. It does not prove the geometric or matching lemmas or recompute the underlying J3 tables.

## 4. Leaf J3 — matrix evaluation and the 75-pair bound

### 4.1 Reference evaluator and optional acceleration

Use the existing definitions for the correctness proof.

```lean
def fastBandEval (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Option ℕ :=
  (matrixInputs k q c prev).roundedValue
```

The name retains the interface of the shard plan. The [pinned Lean 4.33.1 kernel](https://github.com/leanprover/lean4/blob/v4.33.1/src/kernel/type_checker.cpp#L715-L731) reduces Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft and Nat.shiftRight directly on suitable closed numeric arguments, subject to the kernel's size checks. The bit-by-bit cost estimate does not apply to those reductions. Keep [Core.fields](../../src/Uniform2752InteriorBandCore.lean), [Matrix.products](../../src/Uniform2752InteriorBandMatrix.lean) and [Price.unpackMax](../../src/Uniform2752InteriorBandPrice.lean). The last takes a Column and a list of prices and forms the packed sum before extracting lanes. No replacement equality lemmas for these functions are needed.

Keep Price.root as well. Nat.log2 has no entry in that reduction table. Its contribution and that of rootAux should be measured separately. A possible acceleration is to supply a candidate r and check a bracket. For n=0 return 1, as rootAux starts at hi=1. For n>0 and k≥1 check 1≤r and (r−1)^k < n ≤ r^k. The argument order is Price.root n k. For correctness put m=ceil(bitLength(n)/k). Initially lo=0 and hi=2^m satisfy lo^k < n ≤ hi^k since n < 2^bitLength(n) ≤ 2^(mk). Each midpoint test preserves the bracket and leaves a gap of at most half the old gap rounded up. After m steps the gap is at most one, so the fuel m+1 suffices. Strict increase on naturals identifies hi with the checked r. The k=0 case can always use the existing definition. A search for r must fall back to the reference on any failed check. Transcription of the bracket lemma is needed only if this optimization is selected.

A second possible optimization is sharing repeated calls to Rates.site, Price.price, Core.core, Core.tail and Matrix.toBlock within a shard. Use complete argument tuples as keys, including all varying constants. For each table maintain the invariant that every successful lookup returns the value of the original function at that key. Empty tables satisfy it vacuously. A hit uses the invariant. A miss computes the reference value and inserts it, preserving the invariant by splitting on key equality. Induction on the list of calls then gives the original result and the invariant for the returned tables. A precomputed slice table needs the same lookup theorem for every index, including default branches. These cache invariants, the evaluator built from them and its equality to fastBandEval are transcription items for a cached implementation. The reference proof has no cache premise.


### 4.2 Universal soundness theorem `fastBandEval_sound` (zero packed-matrix gap)

**Theorem 4.1 (`fastBandEval_sound`).** *For every $(k, q, c, \mathrm{prev})$ and $y \in \mathbb{N}$, if `fastBandEval k q c prev = some y`, then:*
1. `(matrixInputs k q c prev).roundedValue = some y`,
2. `matrixKernel k q c prev = y` *and* `(matrixInputs k q c prev).roundedValue = some (matrixKernel k q c prev)` *(`BandProof.eval`!)*, *and*
3. `RecurTarget DEN_FOLD (2 ^ 231) (matrixInputs k q c prev).T0 (matrixInputs k q c prev).T4 (matrixInputs k q c prev).blocks (matrixInputs k q c prev).initial` *(`BandProof.recur`!).*

*Proof.* Unfold fastBandEval. Hence `fastBandEval k q c prev = some y` rewrites directly to `(matrixInputs k q c prev).roundedValue = some y` (1). Unfolding `matrixKernel k q c prev = ((matrixInputs k q c prev).roundedValue).getD 0` gives `(some y).getD 0 = y` (2), and applying **Theorem 3.1 (`recurTarget_of_some`)** to (1) immediately yields `RecurTarget` (3). $\square$

### 4.3 Shared data and shard checks

1. **Shared data and soundness modules (`56` small modules — `55` data tables + `1` universal soundness module, $< 1.6\;\mathrm{MB}$ total source, compiled once):**
   - `Uniform2752InteriorBandTerminalTable.lean` (1 file, $< 15\;\mathrm{KB}$): The **157** 5-entry `terminalVec g` vectors for $g \in [18, 174]$, checked once by `decide +kernel` against `N_strict(c, h)` (§3.3.1; Stage 1 takes **0** GMP ops inside the 138 band shards!).
   - `Uniform2752InteriorBandMaskBook0..3.lean` (4 files, $< 350\;\mathrm{KB}$ total): The **192** valid `(book, support, day)` word-law `MaskTab` tables (`4 × 48`), checked once against `Core.masks` (`Core.lean:106`; cf. `CoreCheck.lean` on `main`).
   - `Uniform2752InteriorBandTariffs_q4..q28.lean` (25 files, one per load $q$): Prebinds the $\le 8$ distinct required coverages `c ∈ Wave.coverage q z_q u_q d_q` (`Tariff` records + 32-slice `JN` dot tables, just as `RatesCheck.lean:15-22` prebinds `T243..T250` for $q = 6$), reusing `TransportCheck.FN` and `TransportCheckG.FG` on `main`.
   - `Uniform2752InteriorBandHTable_q4..q28.lean` (25 files, one per load $q$, $\sim 35\;\mathrm{KB}$ each; overall raw share digits $\sim 536\;\mathrm{KB}$ across $26{,}394$ nonzero share vectors under [InteriorHandoff2752](InteriorHandoff2752.md)): The shared 208-sample literal H-table ($200$ tuned bands $\times 3 \times 7$ integers of $\le 224$ bits across $q = 4..28$), certified once per load $q$ with factor $\lambda \in \{1, 257/256\}$ (§3.3.2).
   - `Uniform2752InteriorBandMatrixSound.lean` contains matrixInputs, matrixKernel, recurTarget_of_some, fastBandEval, fastBandEval_sound and the BandProof instantiation. Add the §4.1 cache or bracket proofs only for optimizations actually used.

2. **Leaf band-evaluation shards**
   Partition the 75 pairs into 138 shards of at most 100 bands. The largest pair (0,21) has 241 bands, split as 100, 100 and 41. Run the reference evaluator on each shard, requiring every result to be some y before adding y. Prove once by induction that a successful shard sum gives the sum of matrixKernel and the per-band hypotheses of Theorem 4.1. In particular a failed result cannot be charged as a zero by getD.

   Benchmark the first 100 bands of (0,21) through the shared service. Record time and peak memory for the same output with the reference evaluator and any proposed cache. Check the terminal lookup, rate construction (including roots), core tables, matrix assembly and Value.value separately if needed. The earlier operation and memory projections depended on unverified shortcuts and cannot certify the resource gates for this evaluator.

### 4.4 Complete SHA-256-Verified 75-Pair Ceiling Table `cs75` and Final Closure (for both $\lambda = 1$ and $\lambda = 257 / 256$)

For each $(k, q) \in \mathrm{Fin}\;3 \times \{4, \dots, 28\}$, summing the shard theorems of $(k, q)$ and applying Theorem 4.1 (`fastBandEval_sound`) gives `pairY matrixKernel k q = Y^{\mathrm{mat}}_{k,q} ≤ Y^{\mathrm{aff}}_{k,q}`, where $Y^{\mathrm{aff}}_{k,q}$ is the 20-bit affine reference sum of `cases selected k q` (SHA-256 digest `6d6bd54d6aa88b08c88abf1a5d0f18d1825fce12337949aa73c11dedd5a5dbed`, verified against `Uniform2754WorkerThreeInteriorCheap.sha256`; direct replay confirms $y^{\mathrm{mat}}_{k,q,c} \le y^{\mathrm{aff}}_{k,q,c}$ on every band with max ratio $0.999950239 < 1$). Applying `onePair` ([BandPort2752](BandPort2752.md) §2) with `weight_<k>_<q> : W k q = (a_{k,q} : ℚ) / b_{k,q}` from `Uniform2752InteriorBandTicks_q4..q28.lean` checks the single natural-number inequality

$$a_{k,q} \cdot Y^{\mathrm{mat}}_{k,q} \;\le\; \mathrm{cs75}(k, q) \cdot b_{k,q} \cdot \bigl((16 \cdot 2^k)^q \cdot 2^{200}\bigr)$$

by `decide +kernel` once per $(k, q)$ pair (75 trivial big-int checks total!), discharging `PairBound matrixKernel cs75` with the **exact unchanged `cs75` table**:

The exact 75-entry integer table `cs75 k q` (alongside `spillTicks k q` from [Uniform2752InteriorFoldSpill](../../src/Uniform2752InteriorFoldSpill.lean)) is:

| Load $q$ | `cs75 0 q` ($u=16$) | `spillTicks 0 q` | `cs75 1 q` ($u=32$) | `spillTicks 1 q` | `cs75 2 q` ($u=64$) | `spillTicks 2 q` |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2,967 | 0 | 125 | 0 | 2 | 0 |
| 5 | 51,058 | 0 | 2,402 | 0 | 22 | 0 |
| 6 | 551,535 | 0 | 28,989 | 0 | 258 | 0 |
| 7 | 3,212,286 | 0 | 246,342 | 0 | 2,170 | 0 |
| 8 | 3,897,056 | 0 | 1,444,635 | 0 | 12,729 | 0 |
| 9 | 5,064,699 | 0 | 3,047,211 | 0 | 64,359 | 0 |
| 10 | 7,022,851 | 0 | 2,919,533 | 0 | 269,060 | 0 |
| 11 | 11,768,961 | 0 | 2,816,488 | 0 | 965,926 | 0 |
| 12 | 18,612,618 | 0 | 5,031,196 | 0 | 2,612,666 | 0 |
| 13 | 28,594,227 | 77 | 7,917,636 | 39 | 3,603,951 | 2 |
| 14 | 43,254,278 | 768 | 10,388,030 | 419 | 1,872,417 | 14 |
| 15 | 60,186,537 | 3,838 | 14,482,458 | 2,304 | 798,011 | 73 |
| 16 | 84,648,084 | 12,784 | 20,427,540 | 8,448 | 521,547 | 271 |
| 17 | 105,792,250 | 31,944 | 24,797,455 | 23,235 | 790,235 | 751 |
| 18 | 125,578,544 | 63,865 | 31,502,097 | 51,129 | 826,465 | 1,668 |
| 19 | 145,946,976 | 106,410 | 38,805,614 | 93,766 | 1,218,044 | 3,089 |
| 20 | 160,592,153 | 151,983 | 45,735,612 | 147,406 | 1,532,298 | 4,902 |
| 21 | 169,350,537 | 189,956 | 53,248,078 | 202,781 | 1,807,124 | 6,810 |
| 22 | 164,986,658 | 211,053 | 57,546,385 | 247,985 | 2,052,805 | 8,409 |
| 23 | 119,561,937 | 211,062 | 46,661,788 | 272,960 | 1,765,689 | 9,346 |
| 24 | 109,612,373 | 191,898 | 47,611,078 | 273,160 | 2,010,571 | 9,444 |
| 25 | 87,253,211 | 159,947 | 42,314,120 | 250,599 | 1,501,595 | 8,749 |
| 26 | 68,062,300 | 123,072 | 36,457,016 | 212,235 | 1,276,600 | 7,482 |
| 27 | 59,420,111 | 87,941 | 35,299,189 | 166,918 | 1,307,753 | 5,942 |
| 28 | 49,507,255 | 58,654 | 31,753,215 | 122,536 | 940,252 | 4,404 |
| **Column sums** | **`1,632,531,462`** | **`1,605,252`** | **`560,484,232`** | **`2,075,920`** | **`27,752,549`** | **`71,356`** |

Summing across all three widths gives:
- $\sum_{k,q} \mathrm{cs75}(k, q) = 1{,}632{,}531{,}462 + 560{,}484{,}232 + 27{,}752{,}549 = 2{,}220{,}768{,}243$ ticks,
- $\sum_{k,q} \mathrm{spillTicks}(k, q) = 1{,}605{,}252 + 2{,}075{,}920 + 71{,}356 = 3{,}752{,}528$ ticks,
- At $\lambda = 1$ (exact per-load H-table check): `PairTotal cs75 2224520771` ($2{,}220{,}768{,}243 + 3{,}752{,}528 = 2{,}224{,}520{,}771$, $+14{,}713{,}277$ ticks below $4271/2$),
- At $\lambda = 257 / 256$ (16-bit split-share handoff of [InteriorHandoff2752](InteriorHandoff2752.md)): multiplying only the non-spill band sum by $\lambda$ gives $3{,}752{,}528 + (257 / 256) \cdot 2{,}220{,}768{,}243 \le 2{,}233{,}195{,}647 \le 2{,}233{,}210{,}306 = \lceil 257 \cdot 2{,}224{,}520{,}771 / 256 \rceil$ ($\ge 6{,}023{,}742$ ticks below $2{,}239{,}234{,}048 = 2^{20} \cdot (4271 / 2)$, discharged in milliseconds by `norm_num`).

Finally, instantiating `jointPairs` ([BandPort2752](BandPort2752.md) §2; scaled on the non-spill term by $\lambda \ge 1$) with `P` (§2.2), `covers_P : Covers P` (Theorem 2.1), `drawPaid_P` on `matrixKernel` (§3.4), `pairBound_cs75 : PairBound matrixKernel cs75`, and `pairTotal_cs75` proves

$$2^{20} \cdot \mathrm{Ordinary2754.Triple.Repair.Lag.Physical.totalCost}\;\mathrm{exactRows} \;\le\; N_{\mathrm{ticks}} \qquad \bigl(N_{\mathrm{ticks}} = 2{,}224{,}520{,}771\text{ at }\lambda = 1,\;\text{or }2{,}233{,}210{,}306\text{ at }\lambda = 257/256\bigr),$$

and `interior_joint_2752` (§1.2) divides by $2^{20}$ to yield

$$\mathrm{Ordinary2754.Triple.Repair.Lag.Physical.totalCost}\;\mathrm{exactRows} \;\le\; \frac{4271}{2}$$

with **$14{,}713{,}277$ ticks ($14.031674\;\mu\mathrm{G}$) of margin at $\lambda = 1$** (and **$\ge 6{,}023{,}742$ ticks = $5.744688\;\mu\mathrm{G}$ of margin at $\lambda = 257 / 256$**).

---

## 5. Summary Checklist Against `WrittenCoverage2752.md` Gaps

| Leaf | Gap named in `WrittenCoverage2752.md` | How closed in this specification |
|---|---|---|
| **J1** | Cover & `dom` proved on `Bands.cases selected` (9,704) rather than `InteriorFold.cases` (21,114); no bridge stated | `jointPairs` calls `InteriorFoldRows.joint_of_rows` directly to prove $2^{20} \cdot \mathrm{bill} \le N_{\mathrm{ticks}} \le 2{,}233{,}210{,}306$ ($2{,}224{,}520{,}771$ at $\lambda = 1$); §1.2 bridges in 3 lines to $\mathrm{bill} \le 4271/2$ (`images2752_low_bill`) and $2^{20} \cdot \mathrm{bill} \le 2{,}530{,}580{,}843$ (`images2752_low_bill_of_bands`) with zero $9{,}704 \leftrightarrow 21{,}114$ case-set translation |
| **J1** | Description type, key, and mass were prose only | §2.1–§2.2 give explicit finite Lean type `Desc k q` (with automatic `DecidableEq`, `Fintype`), explicit `Finset (Fin q)` draw extractors (`CentersAt`, `ArrivalsAt`, `ExitsBlock`, `UnresMaskAt`), `descKey`, `Realized`, `descMass`, `triple_date_ge`, and `P k q : PathsAt (Desc k q) k q` |
| **J1** | Cover proof rested on uncited paper lemmas (`Interior` §§3–4, `First` 1a/3a, `Sites` §2) | §2.3–§2.4 prove `covers_P : Covers P` by exact product factorization over $(a, r)$ wiring the Lean theorems already proved on `main`: `Sieve.Large.route` / `demand_bound`, `Sieve.Small.physical_cover`, `Cover.pre_slots`, `Cover.covered_cells`, `Sieve.Later.actual_cover`, `Cover.late_term`, `Near.first_X` / `first_O` / `first_D` / `first_A`, `GuardMask.guard_select`, `Near.sep44` / `sep45`, plus explicit proofs of strict OR-growth on minimal guard permutations and date lower bound $j \ge 5 - k$ |
| **J2** | `Kernel` `f` was not fixed; none of the `BandProof` fields (`inputs`, `prog`, `trace`, `checks`, `recur`, `eval`, `pay`) were proved | §3.1 fixes `matrixKernel` directly on `Matrix.toBlock` + `Value.value` (`DEN_FOLD = CK.mass * (2^88)^4`, `FRONT = 2^231`, zero `PackedMat`); §3.2 proves `RecurTarget` universally (~110 lines, zero `decide`); §3.3 proves `Ends`, `MixFit (2^231)` (via the native-GMP per-load H-table route and $\lambda \in \{1, 257/256\}$ share handoff), and `EntryFit DEN_FOLD` (15 lines via `Response.fits_of_overflow`); §3.4 constructs finite `BandState` ($72{,}384$ states), `prog_λ`, `trace`, `PhysicalDate` (`physical_program`), and whole-fiber `pay` (`Program.trace_pay` + `Law.avg_draw`/`avg_bucket_draw` + `strictConv` + `supplies_shift` + `Labels.chain_bound` + `Encoded.grid_sweep` + `Layout.priced_sel` + `Fanout.physical_bill` + `Arrival.law_bound`) |
| **J3** | Per-case kernel certificates remain to be transcribed | §§4.1–4.2 use the reference matrix evaluator. §4.3 proposes 138 shards. §4.4 gives the 75 pair ceilings at both handoff factors. Verify the shard resource budget by measurement. |
