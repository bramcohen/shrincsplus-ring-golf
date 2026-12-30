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
| Plan 1b (Selected + 20-bit affine reference, per-case rounded) | `Bands.cases selected`: 9,704 cases | `matrixKernel` via `Bands.joint_of_route` | `≤ 2,220,773,147` | `≤ 2,224,525,675` | `≤ 2,121.473002` | `≥ +14,708,373` ticks (`≥ +14.026997` $\mu\mathrm{G}$) | Same kernel, 9,704 `tick_of_nat` checks instead of 75 |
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

#### 3.3.3 `EntryFit DEN_FOLD` on all 11 blocks (direct 15-line proof on `Matrix.toBlock` via `fits_of_overflow`)

Because `matrixInputs` uses `Matrix.toBlock MK` ([Uniform2752InteriorBandMatrix](../../src/Uniform2752InteriorBandMatrix.lean), line 163) directly at `den = DEN_FOLD = CK.mass * (2 ^ 88) ^ 4` — with **no** 20-bit affine `split_fast` approximation and **no** 192-bit `shrink` packing — `EntryFit DEN_FOLD` reduces directly to **`Response.fits_of_overflow`** ([Uniform2752InteriorBandResponse](../../src/Uniform2752InteriorBandResponse.lean), line 42):

1. **Exact structure of `Matrix.matrix` entries at row `c_idx < nrows M`, exit `h ≤ M.l`, and mark `m : Bool`:**
   In `Matrix.matrix MK M` (`Matrix.lean:146`), row `c_idx` applies `Matrix.gather M.l` (`line 138`) to the sum of `M.core.flatMap (Matrix.coreParts MK M)` and `M.tail.flatMap (Matrix.tailParts MK M cap)` filtered by `p.1 == c_idx`. Since `Matrix.gather` sums `Entry` records at each `e.h == h` coordinatewise via `add6`, `Bands.fees DEN_FOLD h m ((Matrix.matrix MK M).getD c_idx [])` ([Uniform2752InteriorBandEntryFit](../../src/Uniform2752InteriorBandEntryFit.lean), line 22) equals `⟨A_left / DEN_FOLD, A_right / DEN_FOLD, A_tail / DEN_FOLD⟩`, where:
   - `A_left` sums `(Matrix.split MK M c_idx h_raw raw).1 * 16 ^ (h_raw - M.l) * MK.scale` over all core rows `(c_idx, h_raw, m.toNat, raw) ∈ M.core` with `min h_raw M.l = h`;
   - `A_right` sums `(Matrix.split MK M c_idx h_raw raw).2 * 16 ^ (h_raw - M.l) * MK.scale` over the same core rows;
   - `A_tail` sums `cap * extra` (`cap = ∏_{i<4} max (2^88) s_i.fee ≥ (2^88)^4`, `extra = ∑ (pw, cnt) ∈ terms, cnt * (max_site - 32 * c_idx) ^ pw`) over all tail rows `(c_idx, h, m.toNat, terms) ∈ M.tail`.
2. **Core summands ($c_b < T.k \wedge m_{\mathrm{blk}, b} < 5$, where `c_idx = c_b`):**
   - By `Core.masks` (`Core.lean:138`) and `Core.core` (`Core.lean:188`), for each mask $M_b < 16$ the unpacked field `raw.getD M_b 0` bounds the weighted block-$b$ word-law × arrival product scaled by `R.MASS = CK.mass / MK.scale` (no carry since `t.2.2 < 2 ^ CK.field = 2 ^ 431`).
   - Multiplying by `Matrix.masks MK M c_b h_raw` (`Slot.excluding 32 s_i (if i < rel then c_b else h_raw)` on active non-freed bits, `2^88` on clear/required/freed bits; scale `(2^88)^4`) and by `16 ^ (h_raw - M.l) * MK.scale` places quiet transitions (`M_b &&& ~free = required M`, `sideBit = false`, $b < 9$) in `A_left / DEN_FOLD` and noisy transitions (`M_b &&& ~free ≠ required M`, `sideBit = true`, or $b \ge 9$ where `sideBit = false` and `M.last = true` puts `total` in `A_left`!) in `A_right / DEN_FOLD` (`A_left / DEN_FOLD` for $b \ge 9$). Thus on the core portion $p_{\mathrm{core}}$ of `phys b fi.f mode c_idx h m`, $p_{\mathrm{core}}.\mathrm{left} \le A_{\mathrm{left}} / \mathrm{DEN\_FOLD}$ and $p_{\mathrm{core}}.\mathrm{right} \le A_{\mathrm{right}} / \mathrm{DEN\_FOLD}$.
3. **Tail summands ($c_b \ge T.k \vee m_{\mathrm{blk}, b} \ge 5$, where `c_idx = min c_b T.k`):**
   - By `Core.tailExact` (`Core.lean:245`, verified `true` by `decide +kernel` on all `1,610` reachable `TailIn` configurations) and `Core.tailCell` (`Core.lean:214`), every tail transition with entering count $c_b \le \mathrm{before}\;b$ (`min c_b T.k = c_idx`), compressed exit `min p.2 T.l = h`, and mark `tag = m.toNat` has block slot product $\le \prod_{i<4} \max(1, s_i.\mathrm{fee} / 2^{88}) = \mathrm{cap} / (2^{88})^4$ and arrival-survival product bounded by `scale * p.1 * 16 ^ (p.2 - T.l) * (max_site - 32 * c_b)^m / CK.mass ≤ scale * p.1 * 16 ^ (p.2 - T.l) * (max_site - 32 * c_idx)^m / CK.mass` (since `c_idx = min c_b T.k ≤ c_b`, so `max_site - 32 * c_b ≤ max_site - 32 * c_idx` in `Nat`!). Summing over both `sideBit = false` (`p_tail.left`) and `sideBit = true` (`p_tail.right`) yields $p_{\mathrm{tail}}.\mathrm{left} + p_{\mathrm{tail}}.\mathrm{right} \le A_{\mathrm{tail}} / \mathrm{DEN\_FOLD}$.
4. **Conclusion by `fits_of_overflow`:** Writing $p = p_{\mathrm{core}} + p_{\mathrm{tail}}$ with nonnegative components,
   $$\max\bigl(p.\mathrm{left} - a.\mathrm{left},\; 0\bigr) + \max\bigl(p.\mathrm{right} - a.\mathrm{right},\; 0\bigr) \;\le\; p_{\mathrm{tail}}.\mathrm{left} + p_{\mathrm{tail}}.\mathrm{right} \;\le\; a.\mathrm{tail},$$
   so **`Response.fits_of_overflow`** proves `Fits (phys b fi.f mode c_idx h m) (fees DEN_FOLD h m _)` in 3 lines of `linarith`, discharging `EntryFit DEN_FOLD`! $\square$

### 3.4 Finite `State`, `Program State`, `trace`, `PhysicalDate`, and Whole-Fiber `pay`

Fix $(k, q)$ with $4 \le q \le 28$, owner width $u := 16 \cdot 2^{k.\mathrm{val}} \in \{16, 32, 64\}$, and $c = (\mathrm{triple}, e, j) \in \mathrm{cases}\;\mathrm{selected}\;k\;q$, with $\mathrm{lo}_{\mathrm{prev}} = \mathrm{previous}\;k\;q\;c$. Throughout §3.4 we write $u = 16 \cdot 2^{k.\mathrm{val}}$ exclusively for the owner width and $\tau : \mathrm{Program.Trace}\;\mathrm{BandState}\;11$ for a 12-vertex program trace.

1. **Finite `State` type (`X := BandState`):**
   ```lean
   structure BandState where
     layer    : Fin 12   -- block boundary 0..11
     change   : Fin 13   -- carried near-sharing change index d ∈ 0..12 (0 before j/4 and at 11)
     flag     : Fin 8    -- 3-bit unresolved carry flag f ∈ 0..7
     count    : Fin 29   -- physical active center count c_b ∈ 0..28 (≤ 28, 18, 12 on Helpers.A)
     exceeded : Bool     -- at layer b+1 (b < 9): whether block b had lo_prev = 0 or exits_b > lo_prev + extra k b
     deriving DecidableEq, Fintype
   ```
   Define the address projection `addr (b : ℕ) (s : BandState) : Address := ⟨s.change.val, s.flag.val, s.count.val⟩`. Note `Fintype.card BandState = 12 * 13 * 8 * 29 * 2 = 72,384`. Carrying `exceeded : Bool` on the destination state at layer $b + 1$ allows `prog.mark b s x` (and `mark : BandState → Prop` inside `PhysicalStep` / `sideCost`) to read directly off `x` whether the block-$b$ exit count $d_{\mathrm{exit}, b}$ satisfied the band admission test, even when different $(m_{\mathrm{blk}, b}, d_{\mathrm{exit}, b})$ pairs yield the same $(c_b, c_{b+1})$.
   *(Remark on local vs carried transitions at $b \ne j/4$:* At an ordinary block $b < 11$ ($b \ne j/4$), an incoming state `s` with `s.change.val = 0` only transitions to `x.change.val = 0` under `mode = 0` (`fi.plain`) and to `x.change.val = d_loc ∈ 1..12` under the local mode `(d_loc, op_loc) ∈ fi.locals`; an incoming state with `s.change.val = d > 0` only transitions to `x.change.val = d` under `fi.plain`. Hence for every fixed `(b, s)` and every fixed `ChangeSource` `(d_out, op, W)` at `(b, s)`, the active successor states `x` have `x.layer.val = b + 1` and `x.change.val = d_out`, disjoint across distinct `d_out`! At $b = j / 4$ (`PhysicalDate.first`), all outgoing transitions reset `x.change.val = 0`, and `PhysicalDate.first` supplies a separate transition function `w_change : Change → BandState → ℚ` for each `d ∈ alternatives` before mixing them via `mixture`! Thus `BandState` needs no extra arc tag.)*

2. **Explicit `trace : Desc k q → Program.Trace BandState 11` and `prog : Program BandState`:**
   - For each $x \in \mathrm{Desc}\;k\;q$:
     - Define the quiet unresolved mask of block $b < 11$ as $\mathrm{quietMask}(j, b) := 2^{j \bmod 4}$ if $b = j / 4$ and $0$ otherwise (matching `required M` in `Matrix.splitWith`, [Uniform2752InteriorBandMatrix](../../src/Uniform2752InteriorBandMatrix.lean), line 100). Define `flagAt x : Fin 12 → Fin 8` recursively by `flagAt x 0 = 0` and, for $0 \le b < 11$,
       $$\mathrm{sideBit}(x, b) \;:=\; \begin{cases} 0 & \text{if } b \ge 9 \;\text{ or }\; (x.\mathrm{unresMask}\;\langle b, \_\rangle).\mathrm{val} = \mathrm{quietMask}(j, b), \\ 1 & \text{otherwise,} \end{cases}$$
       $$\mathrm{flagAt}\;x\;(b + 1) \;:=\; \bigl\langle (2 \cdot (\mathrm{flagAt}\;x\;b).\mathrm{val} + \mathrm{sideBit}(x, b)) \bmod 8,\;\_ \bigr\rangle.$$
       (Note that for $b \in \{9, 10\}$, $\mathrm{sideBit}(x, b) = 0$, so `flagAt x 10 ∈ {0, 2, 4, 6}` and `flagAt x 11 ∈ {0, 4}`, matching `flags` at $b = 10$ and `T0`/`T4` at $b = 11$, as well as `Rates.take` bit lags `flags / 2^(lag - 1) % 2` in [Uniform2752InteriorBandRates](../../src/Uniform2752InteriorBandRates.lean), line 77.)
     - Define `exceededAt x : Fin 12 → Bool` by `exceededAt x 0 = false` and, for $0 \le b < 11$,
       $$\mathrm{exceededAt}\;x\;(b + 1) \;:=\; \mathrm{decide}\bigl(\exists h_9 : b < 9,\;\mathrm{lo}_{\mathrm{prev}} = 0 \;\vee\; \mathrm{lo}_{\mathrm{prev}} + \mathrm{extra}\;k\;\langle b, h_9\rangle < \mathrm{exits9}\;x\;\langle b, h_9\rangle\bigr).$$
     - Note the indexing convention between `Inputs.blocks` and `Program`: `blocks` in `Inputs` runs **backwards** from physical block $10$ (`blocks[0]`) down to physical block $0$ (`blocks[10]`), whereas `Program` and `PhysicalDate` index layers $b = 0, \dots, 10$ **forwards** from turn $0$ to turn $44$, reading `p.blocks[10 - b]? = some B` ([Uniform2752InteriorBandPhysicalDate](../../src/Uniform2752InteriorBandPhysicalDate.lean), line 21) and `Boundary.centers` (`29` at $b = 0$, `7` at $b = 1$, `4` at $b \ge 2$ in [Uniform2752InteriorBandEnds](../../src/Uniform2752InteriorBandEnds.lean), line 15). In the backward DP `value`, local changes generated at physical block $b_{\mathrm{target}} > j / 4$ propagate backward to $b_{\mathrm{first}} = j / 4$, where `B.first = true` mixes `extra` and emits `changes = []`. Accordingly, in forward layer order $b = 0, \dots, 11$, define `changeAt x b : Fin 13` by:
       - For $b \le j / 4$: `changeAt x b = 0`.
       - At $b_{\mathrm{first}} = j / 4$: `x.nearCase` selects the carried change $d(x) \in \{0, \dots, 12\}$ (`0` if no post-block-$b_{\mathrm{first}}$ slot is freed or made compulsory; $1 \dots 6$ if `freeSlot` lies in a later block $b_{\mathrm{target}} > b_{\mathrm{first}}$; $7 \dots 12$ if `compulsoryArr` lies in $b_{\mathrm{target}} > b_{\mathrm{first}}$).
       - For $j / 4 < b \le b_{\mathrm{target}}$: `changeAt x b = d(x)`, returning to `0` for $b > b_{\mathrm{target}}$ (so `changeAt x 11 = 0` always, since $j \le 27 \Rightarrow j + 7 \le 34 < 36$, so $b_{\mathrm{target}} \le 8 < 11$!).
     - Set `stateAt x (b : Fin 12) : BandState := ⟨b, changeAt x b, flagAt x b, x.blockCenters b, exceededAt x b⟩`, and `trace x : Program.Trace BandState 11 := (stateAt x 0, fun b : Fin 11 => stateAt x b.succ)`.
   - Define `prog : Program BandState`:
     - `prog.count s := s.count.val`.
     - `prog.init s := if s.layer = 0 ∧ s.change = 0 ∧ s.flag = 0 ∧ s.exceeded = false ∧ s.count.val ≤ q then (Boundary.binomial u q s.count.val : ℚ) else 0`.
     - `prog.guard s := if s.layer = 11 ∧ s.change = 0 ∧ (s.flag.val = 0 ∨ s.flag.val = 4) ∧ s.exceeded = false ∧ s.count.val ≤ 12 then physGuard s.flag.val s.count.val * 2 ^ 200 else 0`.
     - `prog.mark b _ x := (b < 9 ∧ x.exceeded = true)`.
     - `prog.w b s x`: at active state pairs (`s.layer.val = b`, `x.layer.val = b + 1`, `s.count.val ≤ before b`, `x.count.val ≤ before (b + 1)`, `(b ≥ 9 → x.exceeded = false)`), equals the **unscaled** exact physical block-$b$ transition upper weight $\mathcal{W}_b^{\mathrm{raw}}(s \to x)$ (defined explicitly in Step E(5) below, with **no** `Boundary.scale` multiplier inside `prog.w`); `0` on all other `(b, s, x)`.

3. **Discharging `checks : prog.Checked (matrixInputs k q c prev) BandState ...`:**
   - Apply **`PhysicalProgram.physical_program`** ([Uniform2752InteriorBandPhysicalProgram](../../src/Uniform2752InteriorBandPhysicalProgram.lean), line 11) with `Ends` (§3.3.1), `hq : q ≤ 28`, `EntryFit DEN_FOLD` (§3.3.3), `MixFit (2^231)` (§3.3.2), and `a := addr`.
   - At each $L < 11$ and $s : \mathrm{BandState}$ with $c_L := s.\mathrm{count.val}$:
     - If $s.\mathrm{layer.val} \ne L$ or $c_L > \mathrm{before}\;L$ or $(s.\mathrm{change.val}, s.\mathrm{flag.val}, s.\mathrm{exceeded})$ is not an active state tuple at layer $L$, `prog.w L s = 0`, so **`PhysicalDate.inactive`** applies immediately.
     - If $L \ne j / 4$ and $s$ is active, define the scale-normalized step weight $w_{L,s}(x) := \mathcal{W}_L^{\mathrm{raw}}(s \to x) / \mathrm{Boundary.scale}\;L\;c_L$ (note $\mathrm{Boundary.scale}\;L\;c_L = 16^{c_L - \mathrm{Boundary.centers}\;L} \ge 1 > 0$). Then `up : ∀ x, prog.w L s x ≤ Boundary.scale L c_L * w_{L,s} x` holds with **exact equality**, and **`PhysicalDate.ordinary`** ([Uniform2752InteriorBandPhysicalDate](../../src/Uniform2752InteriorBandPhysicalDate.lean), line 20) applies with `PhysicalStep` (`side x := decide (x.flag.val % 2 = 1)` — satisfying `(2 * fi.f + (side x).toNat) % 8 = x.flag.val` for `link` in [Uniform2752InteriorBandPhysicalStep](../../src/Uniform2752InteriorBandPhysicalStep.lean), line 26) and `cost` verified explicitly in Step E(5) below.
     - If $L = j / 4$ and $s$ is active (so `s.change = 0` and $c_L \le \mathrm{before}(j / 4) \le 28$), factor the physical block-$L$ weight as $\mathcal{W}_L^{\mathrm{raw}}(s \to x) = \sum_{d \in \mathrm{alternatives}} \mathrm{rate}_s(d.1) \cdot \mathcal{W}_{L, d.1}^{\mathrm{raw}}(s \to x)$ with $\mathrm{rate}_s(d.1) \le \lambda \cdot H_{\mathrm{lit}}\;\mathrm{fi.f}\;(\mathrm{index}\;L\;c_L)\;d.1$ ($\lambda \ge 1$ from §3.3.2: $\lambda = 1$ or $\lambda = 257 / 256$). Define the $\lambda$-scaled program `prog_λ` identically to `prog` at all $b \ne j / 4$ and with `prog_λ.w (j / 4) s x := prog.w (j / 4) s x / λ` at $L = j / 4$, set `rate'_s d := rate_s d / λ` and $w_{L,s,d}(x) := \mathcal{W}_{L, d.1}^{\mathrm{raw}}(s \to x) / \mathrm{Boundary.scale}\;L\;c_L$, and apply **`PhysicalDate.first`** (line 30) against the **unchanged** literal table $H_{\mathrm{lit}}$: `up` holds with exact equality (`prog_λ.w L s x = scale L c_L * mixture alternatives rate'_s w_{L,s} x` by linearity of `mixture` in `rate`), `cap : rate'_s d ≤ H_lit fi.f (index L c_L) d` holds by dividing $\mathrm{rate}_s(d) \le \lambda \cdot H_{\mathrm{lit}}(\dots)$ by $\lambda > 0$, and `steps` supplies one `PhysicalStep` per `ChangeSource`. Because $b = j / 4$ occurs **exactly once** in the 11-step `Fin 11` product `InteriorFoldRecur.pathW`, `prog.charge τ = λ * prog_λ.charge τ` for every trace $\tau$!
   - `terminal`, `legal`, `mass`, and `entry` hold directly from the definitions of `prog.guard` and `prog.init` (since for each $c_0 \le 28$, at most the unique state `⟨0, 0, 0, ⟨c_0, _⟩, false⟩` has `prog.init s ≠ 0` when $c_0 \le q$, and for $q < c_0 \le 28$, `binomial u q c_0 = Nat.choose q c_0 * ... = 0`).

4. **Complete transcription-grade proof of whole-fiber `pay` (`DrawPaid P matrixKernel` → `paidSound P`):**
   Set `price k q _ x := avg (fun a => avg ((P k q).mass x a))`. We prove that for every trace $\tau : \mathrm{Program.Trace}\;\mathrm{BandState}\;11$,
   $$\sum_{\substack{x \in (P\;k\;q).\mathrm{members}\;\mathrm{selected}\;c \\ \mathrm{trace}\;x = \tau}} \mathrm{avg}\bigl(\lambda a,\;\mathrm{avg}\;((P\;k\;q).\mathrm{mass}\;x\;a)\bigr) \cdot \bigl(u^q \cdot 2^{200}\bigr) \;\le\; \mathrm{prog.charge}\;\tau.$$

   - **Step A (Reduction from `prog.charge τ` to `prog.product τ` and active-trace guard):**
     Let $S := (P\;k\;q).\mathrm{members}\;\mathrm{selected}\;c$ and $F(\tau) := \{ x \in S \mid \mathrm{trace}\;x = \tau \}$. Write $s_b := \mathrm{InteriorFoldRecur.vert}\;\tau.1\;\tau.2\;b$ for $b \in \mathrm{Fin}\;12$, with $c_b := s_b.\mathrm{count.val}$, $f_b := s_b.\mathrm{flag.val}$, $\delta_b := s_b.\mathrm{change.val}$, and $m_{\mathrm{exc}, b} := s_b.\mathrm{exceeded}$.
     1. If $\tau$ violates any active-trace invariant ($s_0.\mathrm{layer} \ne 0$, $\delta_0 \ne 0$, $f_0 \ne 0$, $m_{\mathrm{exc}, 0} \ne \mathrm{false}$, $c_0 > q$, or for some $b \in \{0, \dots, 10\}$, $s_{b+1}.\mathrm{layer.val} \ne b + 1$ or $c_{b+1} > \mathrm{before}(b+1)$ or $f_{b+1} \notin \{ (2 f_b) \bmod 8, (2 f_b + 1) \bmod 8 \}$ or ($b \ge 9 \wedge (f_{b+1} \ne (2 f_b) \bmod 8 \vee m_{\mathrm{exc}, b+1} = \mathrm{true})$), or $\delta_{11} \ne 0$, or $f_{11} \notin \{0, 4\}$, or $\delta_b$ does not follow a single change $d_\tau \in \{0, \dots, 12\}$ from $b_{\mathrm{first}} = j / 4$ to its target block $b_{\mathrm{target}}$), then no draw in $E(k, q, a, r)$ realizes any $x \in F(\tau)$ (by `Helpers.A` and the definition of `trace` in item 2), so `(P k q).mass x a r = 0` identically on $F(\tau)$ and the LHS is $0 \le \mathrm{prog.charge}\;\tau$.
     2. Assume $\tau$ is active. Note that every $x \in F(\tau) \subseteq S$ has `x.date.val = j` and `x.triple = c.1` (fixed by `c`). Apply **`Program.trace_pay`** ([Uniform2752InteriorBandTracePay](../../src/Uniform2752InteriorBandTracePay.lean), line 14) with `hn : 9 ≤ 11` and `exits := exits9`: `matchesBand` holds by membership in `(P k q).members selected c`; `key` holds by `(descKey x).exits = adjusted k (exits9 x)` (`rfl`); and `marks : prog.exitMarks (trace x) hn selected k q c (exits9 x)` holds because for any $b \in \mathrm{Fin}\;9$, if $\mathrm{lo}_{\mathrm{prev}} = 0$ or $\mathrm{lo}_{\mathrm{prev}} + \mathrm{extra}\;k\;b < \mathrm{exits9}\;x\;b$, then `exceededAt x (b.val + 1) = true`, so `prog.mark b.val s_b s_{b+1}` holds by `rfl`. Pulling $\sum_{x \in F(\tau)}$ inside both `avg` operators via `avg_fsum`, it suffices to prove
        $$\Bigl(\mathrm{avg}\;\lambda a,\;\mathrm{avg}\;\lambda r,\;\sum_{x \in F(\tau)} \mathrm{descMass}\;k\;q\;x\;a\;r\Bigr) \cdot \bigl(u^q \cdot 2^{200}\bigr) \;\le\; \mathrm{prog.init}\;s_0 \cdot \bigl(\mathrm{pathW}\;\mathrm{prog.w}\;0\;\tau.1\;\tau.2 \cdot \mathrm{prog.guard}\;s_{11}\bigr).$$

   - **Step B (Exact upper-bound factorization into `CorePred`, `VecPred`, and `ColPred` and their conditional independence):**
     Transport the target average along `draw k : Ticket ≃ Core k × Vector11 × Column × Event.Other k` via **`Law.avg_draw`** and the helper bucket average via **`Law.avg_bucket_draw`** ([Uniform2752InteriorFoldLaw](../../src/Uniform2752InteriorFoldLaw.lean), lines 58–63). Write the drawn target as $(\gamma_{\mathrm{tgt}}, V_{\mathrm{tgt}}, \kappa_{\mathrm{tgt}}, o_{\mathrm{tgt}})$ and the $q$ drawn helpers as $(\gamma_\ell, V_\ell, \kappa_\ell, o_\ell)_{\ell \in \mathrm{Fin}\;q}$, with $r = (\mathrm{draw}\;k).\mathrm{symm}(\gamma_{\mathrm{tgt}}, V_{\mathrm{tgt}}, \kappa_{\mathrm{tgt}}, o_{\mathrm{tgt}})$, $a_\ell = (\mathrm{draw}\;k).\mathrm{symm}(\gamma_\ell, V_\ell, \kappa_\ell, o_\ell)$, $w_s := (\mathrm{routeOf}\;k\;\gamma_{\mathrm{tgt}}).\mathrm{site}\;s$ ($0 \le s \le 44$), and $p_\ell(s) := (\mathrm{routeOf}\;k\;\gamma_\ell).\mathrm{site}\;s$ ($0 \le s \le 44$).
     1. *Elimination of `Event.Other k`:* By `Alias29ContactsDraw.sample` ([Alias29ContactsDraw](../../src/Alias29ContactsDraw.lean), line 22), **`Law.site_draw`**, `sameDir`, and **`Law.terminal_draw`**, all positions through turn 44 and turn bits $0..43$ read only `Core k`, all turn bits $44..45$ and date-44 terminal ends read only `Core k × Column` (`Column = Bool × Bool × Fin 255`, whose first component $\kappa.1$ is `Event.turn _ 44`), and all digits $0..43$ read only `Vector11`. Hence `Event.Other k` is never read, and **`Law.avg_fst`** (line 45) eliminates $(o_{\mathrm{tgt}}, o)$.
     2. *Pointwise relaxation of `interiorD ∧ Helpers.A ∧ Realized x` to three decoupled predicates:* In `Realized x a r`, negative/minimality constraints (`First`, `Valid`, canonical minimality of `largeArcs`, maximal thinning of `U_t`, and the "least $\ell$" tie-breaker in `siteWitness`) couple different helpers or coordinates. Because every rational weight $\mathrm{wt}(x) := \mathrm{firstCoeff}(x) \cdot (\prod_{t \in \mathrm{Fin}\;44} \mathrm{ordCoeff}(x, t)) / ((\prod_s m_s!) \cdot h!)$ is **nonnegative** and **independent of `x.siteWitness`**, we bound $\mathbf{1}[\mathrm{interiorD}\;k\;q\;a\;r \wedge \mathrm{Helpers.A}\;k\;q\;a\;r \wedge \mathrm{Realized}\;x\;a\;r]$ upward (in the proved direction `LHS ≤ RHS`) by $\mathbf{1}[\mathrm{CorePred}\;x\;\gamma_{\mathrm{tgt}}\;\gamma] \cdot \mathbf{1}[\mathrm{VecPred}\;x\;\gamma_{\mathrm{tgt}}\;\gamma\;V_{\mathrm{tgt}}\;V] \cdot \mathbf{1}[\mathrm{ColPred}\;x\;\gamma_{\mathrm{tgt}}\;\gamma\;\kappa_{\mathrm{tgt}}\;\kappa]$, defined for each $x \in F(\tau)$ as follows:
        - `CorePred x γ_tgt γ` (reads **only** $(\gamma_{\mathrm{tgt}}, \gamma) \in \mathrm{Core}\;k \times (\mathrm{Fin}\;q \to \mathrm{Core}\;k)$):
          (i) `Helpers.A` holds on $(\gamma_{\mathrm{tgt}}, \gamma)$ (`B₁..B₄` read only sites $0..44$ and turns $0..43$);
          (ii) the center sets, entering counts `x.blockCenters`, exit counts `x.blockExits`, extra-arrival tuples `x.extraArr`, `x.compulsoryArr`, and oriented near-case target turns `Near.ob w j 0..z` ($j + 1 + z \le 33 < 44$) all match $(\gamma_{\mathrm{tgt}}, \gamma)$, and $C_{44}(\gamma_{\mathrm{tgt}}, \gamma) := \{ \ell \in \mathrm{Fin}\;q \mid p_\ell(44) = w_{44} \}$ has $|C_{44}| = c_{11} \le 12$;
          (iii) `x.siteWitness` assigns `some ℓ_σ` precisely to the active site slots $\sigma \in \mathrm{Act}(x)$ of `x.largeArcs`, `x.smallSeq`, and `x.ordChoice` (`none` off $\mathrm{Act}(x)$), with **pairwise distinct** labels $\ell_\sigma \ne \ell_{\sigma'}$ whenever $\sigma \ne \sigma'$ lie at the same date (and disjoint from the extra-arrival labels at that date and from $C_s$ within the 10-turn ordinary / 12-turn survivor exclusion windows of §2.4(2)): for every $\sigma \in \mathrm{Act}(x)$ of date $s(\sigma) \le 44$, $p_{\ell_\sigma}(s(\sigma)) = \mathrm{siteOf}(w, \sigma)$; and for every $\sigma \in \mathrm{Act}_{45}(x)$ (date-45 $X$-markers in `lateTree m` for $36 \le t \le 43$; note first-cone dates satisfy $j + 1 + 8 \le 36 \le 44$), $p_{\ell_\sigma}(44) = \mathrm{parent44}(w, \sigma)$ (the unique date-44 parent of $\mathrm{siteOf}(w, \sigma)$ on the outer branch);
          (iv) writing `x.guardPerm = ⟨h, π⟩`, for every $r < h$, $\pi(r) \notin C_{44}(\gamma_{\mathrm{tgt}}, \gamma)$ and $(p_{\pi(r)}(44) - w_{44}) \bmod 2049 \in J := \{512, 513, 1024, 1025, 1536, 1537\}$.
        - `VecPred x γ_tgt γ V_tgt V` (for fixed $(\gamma_{\mathrm{tgt}}, \gamma)$, reads **only** $(V_{\mathrm{tgt}}, V) \in \mathrm{Vector11} \times (\mathrm{Fin}\;q \to \mathrm{Vector11})$):
          $$\mathrm{VecPred}\;x\;\gamma_{\mathrm{tgt}}\;\gamma\;V_{\mathrm{tgt}}\;V \;:=\; \forall b \in \mathrm{Fin}\;11,\; \mathrm{blockUnresMask}_b(\gamma_{\mathrm{tgt}}, \gamma, V_{\mathrm{tgt}, b}, (V_{\ell, b})_\ell) = x.\mathrm{unresMask}\;b,$$
          with `(x.unresMask ⟨j / 4, _⟩).val.testBit (j % 4) = true`.
        - `ColPred x γ_tgt γ κ_tgt κ` (for fixed $(\gamma_{\mathrm{tgt}}, \gamma)$, reads **only** $(\kappa_{\mathrm{tgt}}, \kappa) \in \mathrm{Column} \times (\mathrm{Fin}\;q \to \mathrm{Column})$):
          $$\mathrm{ColPred}\;x\;\gamma_{\mathrm{tgt}}\;\gamma\;\kappa_{\mathrm{tgt}}\;\kappa \;:=\; \Bigl(\forall \sigma \in \mathrm{Act}_{45}(x),\;\kappa_{\ell_\sigma}.1 = \mathrm{reqBit44}(w, \sigma)\Bigr) \;\wedge\; \mathrm{MinGuardPerm}\;\gamma_{\mathrm{tgt}}\;\gamma\;x.\mathrm{guardPerm}\;\kappa_{\mathrm{tgt}}\;\kappa,$$
          where `MinGuardPerm` states that `Masks.Guard` holds at date 44 and `x.guardPerm` is a permutation of $H_{\min}(a, r)$.
     3. *Proof of the pointwise implication (`interiorD ∧ Helpers.A ∧ Realized x → CorePred ∧ VecPred ∧ ColPred`) and conditional independence:*
        - Every clause of `CorePred` holds on `interiorD ∧ Helpers.A ∧ Realized x`:
          - *Same-date active-site distinctness (`ℓ_σ ≠ ℓ_{σ'}`):* In §2.4(2), distinct active sites $\sigma \ne \sigma'$ at the same date $s \le 44$ have $\mathrm{siteOf}(w, \sigma) \ne \mathrm{siteOf}(w, \sigma')$, so $p_{\ell_\sigma}(s) = \mathrm{siteOf}(w, \sigma) \ne \mathrm{siteOf}(w, \sigma') = p_{\ell_{\sigma'}}(s)$, forcing $\ell_\sigma \ne \ell_{\sigma'}$.
          - *Disjointness of active root-site labels $\ell_\sigma$ from extra-arrival labels $E'_s$ and from centers in the exclusion windows (`BandOrder.Ordinary.excludes` / `survivor_excludes`):* Every non-compulsory extra arrival $\ell' \in E'_s$ satisfies `Helpers.ArrivesAt k r (a ℓ') s`, so $p_{\ell'}(s) = \mathrm{arrivalSite}\;k\;r\;s$. For any ordinary or first-cone root site $\sigma \in \mathrm{Act}(x)$ at date $s \le 44$, $\mathrm{siteOf}(w, \sigma) \ne \mathrm{arrivalSite}\;k\;r\;s$ unless $\sigma$ is the near boundary $(z, 2^z)$ in the all-zero `Near.near_A` branch (`Near.first_A` / `Near.near_exclusive` in [Uniform2752InteriorFoldNear](../../src/Uniform2752InteriorFoldNear.lean)), in which case `Realized` item 4 explicitly erased $\ell_0 = \ell_\sigma$ from $E'_{j+1+z}$ (`E'_{j+1+z} = (ArrivalsAt ...).erase ℓ_0`, or $\ell_0 \notin \mathrm{ArrivalsAt}$). Hence $\ell_\sigma \notin E'_s$ in all cases. Likewise, every ordinary/first-cone site $\mathrm{siteOf}(w, \sigma)$ at date $s$ satisfies `BandOrder.Ordinary tape w_site s (siteOf w σ)` ([Uniform2752InteriorBandExclusion](../../src/Uniform2752InteriorBandExclusion.lean), line 23: `w_site s ≠ siteOf w σ` and any center divergence at $t \in [s - 10, s)$ enters `ExitFrame` in the alternate 512-band, disjoint from the outer/sibling marker band), so **`BandOrder.Ordinary.excludes`** (line 27) proves $p_\ell(s) \ne \mathrm{siteOf}(w, \sigma)$ (hence $\ell \ne \ell_\sigma$) for every $\ell \in \mathrm{CentersAt}\;k\;a\;r\;a_{\mathrm{ref}}$ with $a_{\mathrm{ref}} \le s \le a_{\mathrm{ref}} + 10$, and **`BandOrder.survivor_excludes`** (line 48) proves $\ell \ne \ell_\sigma$ for every block-survivor $\ell \in C_{4 b_{\mathrm{first}}} \setminus \mathrm{ExitsBlock}\;k\;a\;r\;b_{\mathrm{first}}$ across $4 b_{\mathrm{first}} \le s \le 4 b_{\mathrm{first}} + 12$.
          - *Date-45 parent decomposition and guard support:* For $\sigma \in \mathrm{Act}_{45}(x)$, `step (p_{ℓ_σ} 44) (Event.turn ℓ_σ 44) = siteOf(w, σ)` decomposes uniquely into $p_{\ell_\sigma}(44) = \mathrm{parent44}(w, \sigma)$ (`CorePred`) and $\kappa_{\ell_\sigma}.1 = \mathrm{reqBit44}(w, \sigma)$ (`ColPred`) because `Near.sep45` ([Uniform2752InteriorFoldGuardSep](../../src/Uniform2752InteriorFoldGuardSep.lean), line 185) excludes the target/sibling parents so the active outer parent at date 44 is unique; and every $\pi(r) \in H_{\min}$ has non-zero guard mask by minimality (§2.4(1)), so `GuardMask.mask_eq_zero_iff` (`Affects`, `Contacts.touchSupport` in [Alias29ContactsGuard](../../src/Alias29ContactsGuard.lean), line 48) forces $(p_{\pi(r)}(44) - w_{44}) \bmod 2049 \in J$.
        - On `interiorD ∧ Realized x`, `deepAt j` gives `¬ Direct ... j`, so **`Cover.unres_at_first`** ([Uniform2752InteriorFoldCover](../../src/Uniform2752InteriorFoldCover.lean)) forces bit $j \bmod 4$ of `x.unresMask (j / 4)` to be `true`, giving `VecPred`; and `Event.regular` gives `Masks.Guard`, giving `ColPred`.
        - Finally, for fixed $(\gamma_{\mathrm{tgt}}, \gamma)$ satisfying `CorePred x γ_tgt γ`, **conditional independence** holds at two levels:
          (a) By **`Law.avg_prod`**, $(V_{\mathrm{tgt}}, V)$ and $(\kappa_{\mathrm{tgt}}, \kappa)$ are independent uniform draws on product spaces, so for every $x \in F(\tau)$ and fixed $(\gamma_{\mathrm{tgt}}, \gamma)$,
          $$\mathrm{avg}_{V, \kappa}\bigl(\mathbf{1}[\mathrm{VecPred}\;x] \cdot \mathbf{1}[\mathrm{ColPred}\;x]\bigr) \;=\; \Bigl(\mathrm{avg}_{V_{\mathrm{tgt}}, V}\;\mathbf{1}[\mathrm{VecPred}\;x]\Bigr) \cdot \Bigl(\mathrm{avg}_{\kappa_{\mathrm{tgt}}, \kappa}\;\mathbf{1}[\mathrm{ColPred}\;x]\Bigr).$$
          (b) Inside `ColPred`, define $L_{45}(x) := \{ \ell_\sigma \mid \sigma \in \mathrm{Act}_{45}(x) \}$ and $L_{\mathrm{aff}}(\gamma_{\mathrm{tgt}}, \gamma) := \{ \ell \in \mathrm{Fin}\;q \mid (p_\ell(44) - w_{44}) \bmod 2049 \in J \cup \{0\} \}$. By **`Near.sep45`**, for every $\sigma \in \mathrm{Act}_{45}(x)$, $(\mathrm{parent44}(w, \sigma) - w_{44}) \bmod 2049 \notin \mathrm{Forbidden} \supseteq J \cup \{0\}$, so **$L_{45}(x) \cap L_{\mathrm{aff}}(\gamma_{\mathrm{tgt}}, \gamma) = \emptyset$**! Moreover, for every $\ell \notin L_{\mathrm{aff}}(\gamma_{\mathrm{tgt}}, \gamma)$ and **every** $\kappa_\ell \in \mathrm{Column}$, `GuardMask.mask (realize (p_ℓ 44) κ_ℓ) (realize w_44 κ_tgt) = 0` by `GuardMask.mask_eq_zero_iff` (`¬ Affects` outside offsets $J \cup \{0\}$). Therefore `MinGuardPerm` reads **only** $(\kappa_{\mathrm{tgt}}, (\kappa_\ell)_{\ell \in L_{\mathrm{aff}}})$, while $\forall \sigma \in \mathrm{Act}_{45}(x),\;\kappa_{\ell_\sigma}.1 = \mathrm{reqBit44}(w, \sigma)$ reads **only** the pairwise distinct coordinates $(\kappa_{\ell_\sigma})_{\sigma \in \mathrm{Act}_{45}(x)}$ in $L_{45}(x)$! Since $\mathrm{Column} = \mathrm{Bool} \times \mathrm{Bool} \times \mathrm{Fin}\;255$ (`card = 1020`, uniform first bit of probability $510 / 1020 = 1/2$), partitioning $\mathrm{Fin}\;q$ into $L_{45}(x)$, $L_{\mathrm{aff}}$, and the complement gives exact factorization:
          $$\mathrm{avg}_{\kappa_{\mathrm{tgt}}, \kappa}\;\mathbf{1}[\mathrm{ColPred}\;x] \;=\; \Bigl(\frac{1}{2}\Bigr)^{|\mathrm{Act}_{45}(x)|} \cdot \mathrm{avg}_{\kappa_{\mathrm{tgt}}, \kappa}\;\mathbf{1}\bigl[\mathrm{MinGuardPerm}\;\gamma_{\mathrm{tgt}}\;\gamma\;x.\mathrm{guardPerm}\;\kappa_{\mathrm{tgt}}\;\kappa\bigr].$$

   - **Step C (Relaxation to all injective tuples matching `N_strict` via offset-tuple decomposition, moving `(g / 2048)^h` to Step E):**
     Fix $(\gamma_{\mathrm{tgt}}, \gamma)$ with $|C_{44}(\gamma_{\mathrm{tgt}}, \gamma)| = c_{11} \le 12$. For each $h \in \{0, \dots, 4\}$ and each **specific offset tuple** $\Delta = (\Delta_0, \dots, \Delta_{h-1}) \in J^h$ ($|J| = 6$), define $N_{\mathrm{strict}}(c_{11}, h; \Delta) \in \mathbb{N}$ to be the number of column tuples $(\kappa_{\mathrm{tgt}}, (\kappa_{\mathrm{ctr}, i})_{i < c_{11}}, (\kappa_{\mathrm{wit}, r})_{r < h}) \in \mathrm{Column} \times \mathrm{Column}^{c_{11}} \times \mathrm{Column}^h$ (out of $1020^{1 + c_{11} + h}$) such that, setting $U_0 := \mathrm{orTuple}_i\;\mathrm{mask}(\mathrm{realize}\;0\;\kappa_{\mathrm{ctr}, i},\;\mathrm{realize}\;0\;\kappa_{\mathrm{tgt}})$ and $U_{r+1} := U_r \mathbin{|||} m_r$ with $m_r := \mathrm{mask}(\mathrm{realize}\;\Delta_r\;\kappa_{\mathrm{wit}, r},\;\mathrm{realize}\;0\;\kappa_{\mathrm{tgt}})$, every $r < h$ satisfies $U_r \ne 15 \wedge (m_r \mathbin{\&} \sim U_r) \ne 0$ and $U_h = 15$.
     1. *Explicit Lean definition of `N_strict` and algebraic proof of $\sum_{\Delta \in J^h} N_{\mathrm{strict}}(c_{11}, h; \Delta) = N_{\mathrm{strict}}(c_{11}, h)$:*
        Define the single-step strict-growth mask convolution on `v, W : Fin 16 → ℕ` by
        $$\mathrm{strictConv}\;v\;W\;z \;:=\; \sum_{\substack{i \in \mathrm{Fin}\;16 \\ i.\mathrm{val} \ne 15}} \sum_{\substack{m \in \mathrm{Fin}\;16 \\ (m.\mathrm{val} \mathbin{\&} \sim i.\mathrm{val}) \ne 0}} \mathbf{1}[(i.\mathrm{val} \mathbin{|||} m.\mathrm{val}) = z.\mathrm{val}] \cdot v\;i \cdot W\;m,$$
        and let $I_{\kappa_{\mathrm{tgt}}}(m) := |\{\kappa \in \mathrm{Column} \mid \mathrm{mask}(\mathrm{realize}\;0\;\kappa, \mathrm{realize}\;0\;\kappa_{\mathrm{tgt}}) = m\}|$ and $O_{\kappa_{\mathrm{tgt}}, \delta}(m) := |\{\kappa \in \mathrm{Column} \mid \mathrm{mask}(\mathrm{realize}\;\delta\;\kappa, \mathrm{realize}\;0\;\kappa_{\mathrm{tgt}}) = m\}|$ for $\delta \in J$. Define `N_strict` directly in Lean as
        $$N_{\mathrm{strict}}(c_{11}, h) \;:=\; \sum_{\kappa_{\mathrm{tgt}} \in \mathrm{Column}} \Bigl(\bigl(\lambda v,\;\mathrm{strictConv}\;v\;\bigl(\textstyle\sum_{\delta \in J} O_{\kappa_{\mathrm{tgt}}, \delta}\bigr)\bigr)^{[h]}\;\bigl((\lambda v,\;\mathrm{GuardMask.conv}\;v\;I_{\kappa_{\mathrm{tgt}}})^{[c_{11}]}\;\mathrm{GuardMask.e0}\bigr)\Bigr)\;15.$$
        Because `strictConv v W z` is **bilinear** in `(v, W)` (`strictConv v (∑_{δ ∈ J} O_{κ_tgt, δ}) = ∑_{δ ∈ J} strictConv v O_{κ_tgt, δ}` by `Finset.mul_sum` and `Finset.sum_comm`), inducting on $h \in \{0, \dots, 4\}$ (`Fintype.piFinset` / `Finset.sum_mul_sum`) expands the $h$-fold iterate into the sum over $\Delta = (\Delta_0, \dots, \Delta_{h-1}) \in J^h$ of the tuple count `GuardMask.cnt` (`Uniform2752InteriorFoldGuardMask.lean:160`), proving $\sum_{\Delta \in J^h} N_{\mathrm{strict}}(c_{11}, h; \Delta) = N_{\mathrm{strict}}(c_{11}, h)$ purely in Lean (`ring` + `Finset.sum_biUnion`, zero appeal to Python).
     2. *Pointwise relaxation from $H_{\min}$ to all injective tuples:* In $F(\tau)$, `x.guardPerm = ⟨h, π⟩` ranges over all $h \in \{0, \dots, 4\}$ and all injective $\pi : \mathrm{Fin}\;h \hookrightarrow \mathrm{Fin}\;q$, weighted by $1 / h!$ (independent of `x.guardPerm` elsewhere in `descMass`). For fixed $(\gamma_{\mathrm{tgt}}, \gamma, \kappa_{\mathrm{tgt}}, \kappa)$, **at most one** subset $H_{\min}$ satisfies `MinGuardPerm`; and when `MinGuardPerm` holds for $\langle h, \pi\rangle$, §2.4(1) implies both $\forall r < h,\;\pi(r) \notin C_{44}$ and strict OR-growth $\mathrm{StrictGrow}(C_{44}, \pi; \kappa_{\mathrm{tgt}}, \kappa)$ (with $U_r \ne 15$ for $r < h$ by minimality of $|H_{\min}| = h$, and $U_h = 15$), while $(p_{\pi(r)}(44) - w_{44}) \bmod 2049$ equals a **unique** $\Delta_r \in J$. Dropping the requirement $\mathrm{Im}(\pi) = H_{\min}$ therefore gives the pointwise upper bound on every $(\kappa_{\mathrm{tgt}}, \kappa)$:
        $$\sum_{h=0}^{4} \frac{1}{h!} \sum_{\pi : \mathrm{Fin}\;h \hookrightarrow \mathrm{Fin}\;q} \mathbf{1}\bigl[\mathrm{MinGuardPerm}\;\gamma_{\mathrm{tgt}}\;\gamma\;\langle h, \pi\rangle\;\kappa_{\mathrm{tgt}}\;\kappa\bigr] \;\le\; \sum_{h=0}^{4} \sum_{\Delta \in J^h} \frac{1}{h!} \sum_{\pi : \mathrm{Fin}\;h \hookrightarrow (\mathrm{Fin}\;q) \setminus C_{44}} \Bigl(\prod_{r=0}^{h-1} \mathbf{1}\bigl[p_{\pi(r)}(44) = w_{44} + \Delta_r\bigr]\Bigr) \cdot \mathbf{1}\bigl[\mathrm{StrictGrow}(C_{44}, \pi; \kappa_{\mathrm{tgt}}, \kappa)\bigr]$$
        (addition in `Fin 2049` modulo $2049$).
     3. *Explicit Lean proof of translation invariance of `Masks.supplies` and exact `Column` average per $(h, \Delta, \pi)$:*
        First prove `supplies_shift (s : Fin 2049) (a b : Contacts.End) (i : Fin 4)` ([Alias29ContactsGuard](../../src/Alias29ContactsGuard.lean), line 127, and [Alias29ContactsMasks](../../src/Alias29ContactsMasks.lean), line 9): let `shiftSite (s x : Fin 2049) : Fin 2049 := ⟨(x.val + s.val) % 2049, Nat.mod_lt _ (by decide)⟩` and `shiftEnd (s : Fin 2049) (e : Contacts.End) : Contacts.End := ⟨shiftSite s e.x, e.u, e.v, e.word⟩`. Under `step x d = ⟨(2 * x.val + d.toNat) % 2049, _⟩`, shifting inputs by `+ s` shifts 1-step children (`mid`/`opp`) by `+ 2s % 2049` and 2-step grandchildren (`leaf`/`sib`) by `+ 4s % 2049`:
        - `step (shiftSite s x) d = shiftSite ⟨(2 * s.val) % 2049, _⟩ (step x d)` (by `Nat.mul_add`, `Nat.add_mod`), and
        - `step (step (shiftSite s x) d) d' = shiftSite ⟨(4 * s.val) % 2049, _⟩ (step (step x d) d')`.
        Because `shiftSite c` ($c \in \{2s \bmod 2049,\; 4s \bmod 2049\}$) is a bijection on `Fin 2049` (`shiftSite c z₁ = shiftSite c z₂ ↔ z₁ = z₂` by `Fin.ext` and `omega`), every site equality in `GuardR` (`a.mid = b.opp`, `a.opp = b.opp`, both shifted by `2s`), `GuardS` (`a.leaf = b.sib`, `a.sib = b.sib`, both shifted by `4s`), `GuardT` (`a.leaf = b.leaf`, `a.sib = b.leaf`, both shifted by `4s`), and `GuardX` (`Pair a.mid (step b.opp v)`, both sides shifted by `4s`) holds on `(shiftEnd w_44 a, shiftEnd w_44 b)` **iff** it holds on `(a, b)`, while `e.word` is unchanged. Thus `Masks.supplies (shiftEnd w_44 a) (shiftEnd w_44 b) i ↔ Masks.supplies a b i` (and `GuardMask.mask (realize (w_44 + δ) κ) (realize w_44 κ_tgt) = GuardMask.mask (realize δ κ) (realize 0 κ_tgt)`).
        Now fix $h$, $\Delta \in J^h$, and injective $\pi : \mathrm{Fin}\;h \hookrightarrow (\mathrm{Fin}\;q) \setminus C_{44}$ satisfying $\forall r < h,\;p_{\pi(r)}(44) = w_{44} + \Delta_r$. Because $C_{44}$ ($c_{11}$ distinct indices) and $\pi(0), \dots, \pi(h-1)$ ($h$ pairwise distinct indices outside $C_{44}$) form $c_{11} + h$ **pairwise distinct** coordinates of `Fin q`, **`Law.avg_fst`** integrates out the remaining $q - c_{11} - h$ helper columns, and `supplies_shift w_44` identifies the uniform average of $\mathbf{1}[\mathrm{StrictGrow}(C_{44}, \pi; \kappa_{\mathrm{tgt}}, \kappa)]$ over $\mathrm{Column} \times \mathrm{Column}^{c_{11} + h}$ with
        $$\frac{N_{\mathrm{strict}}(c_{11}, h; \Delta)}{1020^{1 + c_{11} + h}},$$
        which is **independent of $(\gamma_{\mathrm{tgt}}, \gamma, \pi)$**!
     4. *Moving $(g_{f_{11}} / 2048)^h$ cleanly to Step E:* Pulling $\sum_{h=0}^4 \sum_{\Delta \in J^h} \frac{N_{\mathrm{strict}}(c_{11}, h; \Delta)}{1020^{1 + c_{11} + h} \cdot h!}$ outside the `Core k` expectation leaves, inside the `Core k` expectation for each fixed $(h, \Delta)$, the sum over injective tuples $\pi : \mathrm{Fin}\;h \hookrightarrow (\mathrm{Fin}\;q) \setminus C_{44}$ of $\prod_{r=0}^{h-1} \mathbf{1}[p_{\pi(r)}(44) = w_{44} + \Delta_r]$ — i.e., $h$ distinct non-root terminal contacts $Y_{\mathrm{guard}}(h, \Delta) = \{\mathrm{gslot}_0, \dots, \mathrm{gslot}_{h-1}\}$, where $\mathrm{gslot}_r$ requests the **single fixed date-44 site** $w_{44} + \Delta_r \in \mathrm{Fin}\;2049$! Note that in `Rates.finish` ([Uniform2752InteriorBandRates](../../src/Uniform2752InteriorBandRates.lean), line 148), `prices.guard = [3, 7].map (fun f => cdiv (site K I sel 44 11 f true) 32)` computes the **single-site** unscaled guard price $g_{f_{11}}$ ($f' = 3$ for $f_{11} = 0$, $f' = 7$ for $f_{11} = 4$, since lags $9..11$ at date $44$ lie in block $8$ = bit $2$ of $f_{11}$ while bits $0, 1$ are conservatively set to $1$). Once Step E bounds the `Core k` expectation for each fixed $(h, \Delta)$ by the $(h, \Delta)$-independent 11-block factor times $\prod_{r=0}^{h-1} (\mathrm{bill.Q}\;\mathrm{gslot}_r / 2048) \le (g_{f_{11}} / 2048)^h$, summing over $(h, \Delta)$ and multiplying by $2^{200}$ recovers
        $$\sum_{h=0}^{4} \Bigl(\sum_{\Delta \in J^h} N_{\mathrm{strict}}(c_{11}, h; \Delta)\Bigr) \frac{g_{f_{11}}^h \cdot 2^{200}}{1020^{1 + c_{11} + h} \cdot h! \cdot 2048^h} \;=\; \sum_{h=0}^{4} \frac{N_{\mathrm{strict}}(c_{11}, h) \cdot g_{f_{11}}^h}{1020^{1 + c_{11} + h} \cdot h! \cdot 2048^h} \cdot 2^{200} \;=\; \mathrm{prog.guard}\;s_{11}.$$

   - **Step D (Exact conditional `Vector11` expectation $\to$ 11 independent block word laws):**
     Fix $(\gamma_{\mathrm{tgt}}, \gamma)$ with block-$b$ entering center count $c_b$, block-$b$ exiting center count $d_{\mathrm{exit}, b}$ (so $c_{b+1} = c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b - d_{\mathrm{exit}, b}$), compulsory arrival bit $\mathrm{forced}_b \in \{0, 1\}$, and $m_{\mathrm{blk}, b} = \sum_{s=4b}^{4b+3} m_s$ extra arrivals in block $b$. Since `Vector11` is a product $\prod_{b=0}^{10} \mathrm{BlockWord}_b$ across the 11 blocks, **`Law.avg_prod`** factors $\mathrm{avg}_{V_{\mathrm{tgt}}, V}\;\mathbf{1}[\mathrm{VecPred}\;x]$ into $\prod_{b=0}^{10} W_b(\gamma_{\mathrm{tgt}}, \gamma, M_b)$, where $M_b = (x.\mathrm{unresMask}\;b).\mathrm{val}$:
     1. When $c_b < k_{\mathrm{book}(b)}$ and $m_{\mathrm{blk}, b} < 5$ (`K.small = 5`): on fixed arrival days $(d_1, \dots, d_{m_{\mathrm{blk}, b}}) \in \{0, 1, 2, 3\}^{m_{\mathrm{blk}, b}}$ and center divergence profiles, Möbius inversion **`Core.pack`** ([Uniform2752InteriorBandCore](../../src/Uniform2752InteriorBandCore.lean), line 64) over the 16 subsets of `Fin 4` expresses $W_b(\gamma_{\mathrm{tgt}}, \gamma, M_b)$ as $t_{M_b} / (M.n \cdot (16 M.n)^{c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b})$, bounded upward by the ceiling field `z_{M_b} / M.law` stored in **`Core.masks`** (line 106, after factoring out $1 / ((2 \cdot K.b)^{m_{\mathrm{blk}, b}} \cdot m_{\mathrm{blk}, b}!)$ for the extra arrivals).
     2. When $c_b \ge k_{\mathrm{book}(b)}$ or $m_{\mathrm{blk}, b} \ge 5$ (the tail regime): bound $W_b(\gamma_{\mathrm{tgt}}, \gamma, M_b) \le 1$ (valid in the proved upper direction, setting `cap = K.cost` on every mask!), leaving the pure turn-bit survival polynomial $(15 x_{\mathrm{sup}} + z_{\mathrm{sup}})$ of **`Core.tail`** (line 229).

   - **Step E (`Core k` expectation: explicit matching construction, `orders.valid`, `Encoded.grid_sweep`, and exact equality to `pathW`):**
     Now fix $(h, \Delta) \in \bigcup_{h=0}^4 (\{h\} \times J^h)$, fix a mask tuple $(M_0, \dots, M_{10})$ compatible with $(f_0, \dots, f_{11})$ (meaning $\mathrm{sideBit}(M_b, b) = f_{b+1} \bmod 2$ for $0 \le b < 11$, and $M_{b_{\mathrm{first}}}.\mathrm{testBit}(j \bmod 4) = \mathrm{true}$), fix block arrival counts $(m_{\mathrm{blk}, 0}, \dots, m_{\mathrm{blk}, 10})$ and exit counts $(d_{\mathrm{exit}, 0}, \dots, d_{\mathrm{exit}, 10})$ compatible with $c_{b+1} = c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b(d_\tau) - d_{\mathrm{exit}, b}$ and $m_{\mathrm{exc}, b+1}$, and take $u^q$ times the `Core k` expectation, pairing the single $(1/2)^{|\mathrm{Act}_{45}(x)|}$ factor from Step B(3b) (`κ_{ℓ_σ}.1 = reqBit44(w, σ)` on `Column`) with each date-45 site's date-44 `Core k` hit event $p_{\ell_\sigma}(44) = \mathrm{parent44}(w, \sigma)$ to form the **single** 45-step `Core k × Bool` site-hit probability at $s = 45$ (**counted once, never twice**):
     1. *Initial center set $C_0$:* Sum over the $\binom{q}{c_0}$ subsets $C_0 \subseteq \mathrm{Fin}\;q$ of size $c_0$. Conditioning on $\gamma_\ell.\mathrm{start} = w_0$ for $\ell \in C_0$ (probability $u^{-c_0}$) and $\gamma_\ell.\mathrm{start} \ne w_0$ for $\ell \notin C_0$ (probability $((u - 1)/u)^{q - c_0}$), multiplied by $u^q$, gives exact factor
        $$\binom{q}{c_0} (u - 1)^{q - c_0} \;=\; \mathrm{Boundary.binomial}\;u\;q\;c_0 \;=\; \mathrm{prog.init}\;s_0,$$
        leaving $(\gamma_\ell)_{\ell \notin C_0}$ independent with $\gamma_\ell.\mathrm{start}$ uniform on the $u - 1$ non-target starting sites and $(\gamma_\ell)_{\ell \in C_0}$ starting at $w_0$ with independent uniform 44-turn bitstrings!
     2. *Near-case target-turn prefix at $b_{\mathrm{first}} = j / 4$:* Conditioning on $\gamma_{\mathrm{tgt}}$, if $d_\tau \in \{1, \dots, 6\}$ (`freeSlot` at $j + 1 + f$ for $f = d_\tau - 1$), the target's oriented turn bits after $j$ satisfy the $(f + 1)$-bit prefix `(0^f, 1)` (`∀ l < f, Near.ob w j l = false ∧ Near.ob w j f = true`, §2.2 item 4) of probability $2^{-(f+1)}$; if $d_\tau \in \{7, \dots, 12\}$ (`compulsoryArr` at $j + 1 + z$ for $z = d_\tau - 7$), the target's $z + 1$ oriented turn bits `Near.ob w j 0..z` satisfy $0^{z+1}$ (probability $2^{-(z+1)}$) **and** helper $\ell_0$ at `siteA w (j + 1 + z)` takes the arriving turn bit `!(w.dir (j + 1 + z))` (probability $1/2$, combined factor $2^{-(z+2)}$); if $d_\tau = 0$, probability $\le 1$. These exact factors $1, 2^{-(f+1)}, 2^{-(z+2)}$ match `unchanged`, `released`, and `compulsory` in **`FirstTerms.exact_mix`** ([Uniform2752InteriorBandMixShape](../../src/Uniform2752InteriorBandMixShape.lean), line 31) divided by $128$.
     3. *Explicit matching construction and complete proof of `orders.valid` (`Uniform2752InteriorBandMatching` + `Uniform2752InteriorBandLabels` + `Uniform2752InteriorBandExclusion`):*
        Fix the center-run trajectories and block arrival dates $(d_{b, 0} \le \dots \le d_{b, m_{\mathrm{blk}, b}-1}) \in \{0, 1, 2, 3\}^{m_{\mathrm{blk}, b}}$ (noting that summing over per-turn arrival permutations divided by $\prod_{s=4b}^{4b+3} m_s!$ across all compositions $m_{4b} + \dots + m_{4b+3} = m_{\mathrm{blk}, b}$ equals $1 / m_{\mathrm{blk}, b}!$ times the sum over ordered $m_{\mathrm{blk}, b}$-tuples of distinct arriving labels with their dates in $\{0, 1, 2, 3\}^{m_{\mathrm{blk}, b}}$). Let $A_{\mathrm{slots}} := \{ t < j \mid M_{t/4}.\mathrm{testBit}(t \bmod 4) \}$, $D_{\mathrm{slots}} := \{ t > j \mid M_{t/4}.\mathrm{testBit}(t \bmod 4) \wedge t \ne t_{\mathrm{free}}(d_\tau) \}$, and $I_{\mathrm{roots}} := A_{\mathrm{slots}} \cup \mathrm{insert}\;g.\mathrm{first}\;D_{\mathrm{slots}}$. Let $L = g.\mathrm{layout}\;w$ be the band layout over finite site index type $\iota$, where $L.\mathrm{model.Y} = Y_{\mathrm{arr}} \sqcup Y_{\mathrm{guard}}(h, \Delta)$ consists of the $\sum_{b=0}^{10} m_{\mathrm{blk}, b}$ extra-arrival slots (plus the single compulsory arrival slot at $j + i + 1$ when $d_\tau \in \{7, \dots, 12\}$) and the $h$ single-offset terminal guard slots $\mathrm{gslot}_r$ at date 44, site $w_{44} + \Delta_r$.
        - **Constructing the matching configuration $c_{\mathrm{conf}} : \mathrm{Slot} \to \mathrm{Conf}\;\iota$ from each label assignment:** Fix a monomial choice $m_t \in L.\mathrm{model.Mon}\;t$ for each $t \in I_{\mathrm{roots}}$ ($c_{\mathrm{conf}}(t) = \mathrm{empty}$ for $t \notin I_{\mathrm{roots}}$), and put $U_0 := L.\mathrm{model.Y} \cup \bigcup_{t \in I_{\mathrm{roots}}} m_t$. On any helper label map $\lambda : U_0 \to \mathrm{Fin}\;q$ realized by `CorePred`, consider for each helper $\ell \in \mathrm{Fin}\;q$ the set $S_\ell := \{ y \in U_0 \mid \lambda(y) = \ell \}$. By `CorePred` item (iii), no two elements of $S_\ell$ have the same date, so $S_\ell$ is strictly ordered by chronological contact date $s(y_0) < s(y_1) < \dots < s(y_{r-1})$. Moreover, an extra-arrival slot $y \in Y_{\mathrm{arr}}$ enters the target center at $s(y) + 1$ (and either stays at center or exits later, handled by the run-exit term `bill.exits`), and a terminal guard slot $y \in Y_{\mathrm{guard}}$ sits at date $44$ (after all root dates $\le 43$, and disjoint from date-45 markers by `Near.sep45`), so every non-last element $y_a$ ($a + 1 < r$) that is a root site $y_a \in L.\mathrm{model.sitesOf}\;t_a$ ($t_a \in I_{\mathrm{roots}}$) with successor $y_{a+1}$ satisfies **either** $y_{a+1} \in L.\mathrm{model.Y}$ **or** $y_{a+1} \in L.\mathrm{model.sitesOf}\;t_{a+1}$ with $t_a < t_{a+1}$: indeed, by **`RootDeduct.order_of_lags`** (minimum gap $\ge 10$ turns between two contacts of the same helper outside a center exit, while every ordinary/first cone has depth $\le 9$), $s(y_{a+1}) \ge s(y_a) + 10$ forces $t_a < t_{a+1}$ (`L.model.allowed t_a y_{a+1}`). Setting $(c_{\mathrm{conf}}\;t_a).2\;y_{a+1} := \mathrm{some}\;y_a$ for every such consecutive root-to-next pair $(y_a, y_{a+1})$ (and `none` otherwise) produces a valid matching configuration **`L.model.ok I_roots c_conf`** ([Uniform2752InteriorFoldRootElim](../../src/Uniform2752InteriorFoldRootElim.lean), line 63): $(c_{\mathrm{conf}}\;t).1 = m_t \in \mathrm{Mon}\;t$; every tail $y_a \in m_{t_a}$ has at most one successor $y_{a+1}$ in $S_\ell$ (`localOK`); every head $y_{a+1}$ lies in $U_0 = L.\mathrm{model.U}\;I_{\mathrm{roots}}\;c_{\mathrm{conf}}$; and every head $y_{a+1}$ has at most one predecessor $y_a$ in $S_\ell$. Furthermore, conditioned on helper $\ell$ visiting $y_a$ at date $s(y_a)$ (and outside center runs), its conditional probability of hitting $y_{a+1}$ at date $s(y_{a+1})$ is bounded by `(bill.exits y_{a+1} + L.model.δ y_a y_{a+1}) / 2048` (`BandSites.rate_bound` in [Uniform2752InteriorBandBudget](../../src/Uniform2752InteriorBandBudget.lean), line 18, splitting by union bound into the center-exit branch `bill.exits` and the root-transport edge branch `L.model.edge (some y_a) y_{a+1} = δ(y_a, y_{a+1}) / 2048`, which `M.excess I_roots c_conf` pays!).
        - **Defining `orders : L.model.Assignment I_roots bill.b (Fin q)` ([Uniform2752InteriorBandMatching](../../src/Uniform2752InteriorBandMatching.lean), line 28):**
          For each configuration $c_{\mathrm{conf}}$ satisfying `L.model.ok I_roots c_conf`, let $U(c_{\mathrm{conf}}) := L.\mathrm{model.U}\;I_{\mathrm{roots}}\;c_{\mathrm{conf}}$ have cardinality $N = |U(c_{\mathrm{conf}})|$. Define the enumeration bijection `site c_conf hc : Fin N ≃ ↥(U(c_conf))` by sorting $U(c_{\mathrm{conf}})$ linearly in **sweep order**:
          1. first all sites of roots $t \in A_{\mathrm{slots}}$ ordered by $(s(y), \mathrm{siteIdx}(y))$;
          2. next all extra-arrival sites in blocks $b < b_{\mathrm{first}}$ ordered by $(b, \mathrm{arrIdx})$;
          3. next all sites of $g.\mathrm{first}$ ($t = j$) ordered by **`a.rank`** (`Encoded.order` in [Uniform2752InteriorBandEncodedSweep](../../src/Uniform2752InteriorBandEncodedSweep.lean), line 21, which respects chronological date $s(i) < s(i') \Rightarrow a.\mathrm{rank}\;i < a.\mathrm{rank}\;i'$, and `Set.BijOn a.rank m_j (range m_j.card)` by `Encoded.number`);
          4. next all sites of roots $t \in D_{\mathrm{slots}}$ and extra/compulsory arrivals in blocks $b \ge b_{\mathrm{first}}$, interleaved in chronological block/date order $(s(y), \mathrm{roleOrder}(y))$;
          5. finally the $h$ terminal guard sites $\mathrm{gslot}_0, \dots, \mathrm{gslot}_{h-1}$ at date $44$.
          Note that every directed edge $x_{\mathrm{tail}} \to y_{\mathrm{head}}$ in $c_{\mathrm{conf}}$ satisfies $s(x_{\mathrm{tail}}) + 10 \le s(y_{\mathrm{head}})$ (or $y_{\mathrm{head}} \in Y_{\mathrm{guard}}$ at date $44$ after $s(x_{\mathrm{tail}}) \le 43$), so **$x_{\mathrm{tail}}$ strictly precedes $y_{\mathrm{head}}$ in `site c_conf hc`**!
          Set `(order c_conf).length := N`, `(order c_conf).c i := L.model.basic I_roots bill.b c_conf (site c_conf hc ⟨i, _⟩).val` (so `Assignment.charge` holds by **`rfl`**!), and `(order c_conf).w i pref ℓ` to be the conditional single-step hit probability of helper $\ell$ at site $y_i = (\mathrm{site}\;c_{\mathrm{conf}}\;hc\;i).\mathrm{val}$ given the prefix labels `pref : Fin i → Fin q`: if $y_i$ is a **matched head** (`∃ t ∈ I_roots, (c_conf t).2 y_i = some x_tail`, where $x_{\mathrm{tail}} = y_{i_0}$ with $i_0 < i$), then $w\;i\;\mathrm{pref}\;\ell := \mathbf{1}[\ell = \mathrm{pref}\;i_0]$ (the conditional transition factor $\delta(x_{\mathrm{tail}}, y_i) / 2048$ is already factored into `M.excess I_roots c_conf`!); if $y_i$ is an **unmatched nonhead** (`∀ t ∈ I_roots, (c_conf t).2 y_i = none`), then $w\;i\;\mathrm{pref}\;\ell$ is `0` when $\ell$ violates the prefix exclusion set $E_i(\mathrm{pref})$ below, and otherwise equals helper $\ell$'s base+exit probability of hitting $y_i$ (divided by $1$ here, since $(1/2)$ for $s(y_i) = 45$ is already included in `Rates.basic u q 45`!).
        - **Complete proof of `orders.valid` (`Labels.Order.Valid`, [Uniform2752InteriorBandLabels](../../src/Uniform2752InteriorBandLabels.lean), line 56):**
          Fix $c_{\mathrm{conf}}$ with `hc : L.model.ok I_roots c_conf`:
          - *Nonnegativity (`valid.1` and `valid.2.1`):* Every probability/indicator `w i pref ℓ ≥ 0`, and `c i` is either `1 ≥ 0` (head) or `bill.b y_i / 2048 = (max (bill.basic y_i - bill.deduct y_i) 0 + bill.exits y_i) / 2048 ≥ 0` (`bill.exits0 y_i ≥ 0`).
          - *`StepBound (w i pref) (c i)` on every feasible prefix (`chain w i pref ≠ 0`, `valid.2.2`):* Let $y = y_i$.
            - **Case 1 ($y$ is a matched head, $(c_{\mathrm{conf}}\;t_0).2\;y = \mathrm{some}\;x_{\mathrm{tail}}$ with $x_{\mathrm{tail}} = y_{i_0}$, $i_0 < i$):** Then `c i = 1` (`Model.basic` `if_neg`), `w i pref (pref i_0) = 1 ≤ 1`, and `w i pref ℓ = 0` for all $\ell \ne \mathrm{pref}\;i_0$. This satisfies **`StepBound` Branch 1** (`Or.inl ⟨pref i_0, le_rfl, fun ℓ ne => if_neg ne⟩`).
            - **Case 2 ($y$ is an unmatched nonhead, $\forall t \in I_{\mathrm{roots}},\;(c_{\mathrm{conf}}\;t).2\;y = \mathrm{none}$):** Then `c i = bill.b y / 2048 = (max (bill.basic y - bill.deduct y) 0 + bill.exits y) / 2048`. If $s(y) \le 5 - k.\mathrm{val}$, then by `Helpers.site_eq k _ s(y)` (just as in `triple_date_ge`, §2.2 item 2) no non-center helper can collide with `siteOf w y` mod $2049$ (`Rates.basic u q s(y) = (0, 0)` in [Uniform2752InteriorBandRates](../../src/Uniform2752InteriorBandRates.lean), line 15), so `w i pref ≡ 0`, which satisfies `StepBound 0 (c i)` trivially (`StepBound` Branch 1 with any index since $0 \le c_i$). Otherwise $s(y) \ge 6 - k.\mathrm{val}$: in `Rates.basic u q s(y)` (lines 15–20), the ceiling non-exit budget is $L := \mathrm{bill.basic}\;y = (\mathrm{Rates.basic}\;u\;q\;s(y)).1$ (divided by $2$ at an arrival turn or at $s(y) = 45$ via one extra independent turn bit). Explicitly:
              - **`(q : ℚ) ≤ L` and `base ℓ ≤ L / q` (`StepBound` Branch 3 premises):** At $s(y) \in [6 - k.\mathrm{val},\; 44]$, `Rates.basic` sets $b_{\mathrm{raw}} = \max(\lfloor 2048 / u \rfloor + 1,\; q) \cdot q_{\mathrm{mult}}$ (more precisely, in `Uniform2754WorkerThreeInteriorPrices.basic` / `Rates.basic`, for $s \ge 6 - k$ each of the $q$ non-center helpers starting uniformly among the $u - 1$ non-$w_0$ owners and taking $s$ uniform turn bits hits a given site with probability at most $\lceil 2^s / 2049 \rceil / ((u - 1) \cdot 2^s) \le \mathrm{perHelper}(u, s) / 2048$, and `Rates.basic` sets $L = q \cdot \mathrm{perHelper}(u, s)$ with integer $\mathrm{perHelper}(u, s) \ge 1$ — or $\ge 1/2$ at a half-step arrival/date-45 site where $L \ge q$ still holds on all reachable sites because $u \le 64 \implies \mathrm{perHelper} \ge 32/2 = 16 \ge 1$, so $L = q \cdot \mathrm{perHelper} \ge q \cdot 1 = q$!). Thus `(q : ℚ) ≤ L` and, for every helper $\ell \notin C_0 \cup E_i(\mathrm{pref})$, $2048 \cdot \mathrm{base}\;\ell \le \mathrm{perHelper} = L / q$ (`0 ≤ base ℓ = 0 ≤ L / q` on $\ell \in C_0 \cup E_i(\mathrm{pref})$).
              - **Single date-45 factor $1/2$ (no double counting):** For any date-45 marker $y = \sigma \in \mathrm{Act}_{45}(x)$, Step B(3b) factored $(1/2)^{|\mathrm{Act}_{45}(x)|}$ out of the `Column` average (`κ_{ℓ_σ}.1 = reqBit44(w, σ)`), and Step E's opening line paired that single $1/2$ factor per $\sigma \in \mathrm{Act}_{45}(x)$ with helper $\ell_\sigma$'s `Core k` probability of hitting `parent44(w, σ)` at date $44$. Their product is helper $\ell_\sigma$'s 45-step hit probability at `siteOf(w, σ)` ($s(y) = 45$), which is bounded by `(Rates.basic u q 45).1 / (q * 2048)` — **counted once and never twice**.
              Applying **`StepBound` Branch 3 (`Or.inr (Or.inr Scaled)`)** with $B = 2048 > 0$, $L = \mathrm{bill.basic}\;y \ge q$, $A = \mathrm{bill.exits}\;y$, and $\sum_\ell \mathrm{extra}\;\ell \le \mathrm{bill.exits}\;y = A$, it suffices to exhibit $E_i(\mathrm{pref}) \subseteq \mathrm{Fin}\;q$ on which `base ℓ = 0` with `(bill.deduct y : ℚ) ≤ E_i(pref).card`:
              1. *Ordinary root site $y \in L.\mathrm{model.sitesOf}\;t$ ($t \in A_{\mathrm{slots}} \cup D_{\mathrm{slots}}$) at date $s(y)$ in block $b = t / 4$:* Every ordinary marker/direct/outer site satisfies `BandOrder.Ordinary tape target (s y) (siteOf w y)` (`BandCover2752` §3). Let $C_{\mathrm{ref}}$ be the block-$b$ entering center set $C_{4b}$ (of size $c_b$) when $t < j$, or the post-block-$b$ surviving/updated center set $C_{4(b+1)}$ (of size $c_{b+1} = h_b$, at turn $a_{\mathrm{ref}} = 4b$ or $4b + 4$ within $10$ turns of $s(y) \in [t, t+9]$!). By **`BandOrder.Ordinary.excludes`** ([Uniform2752InteriorBandExclusion](../../src/Uniform2752InteriorBandExclusion.lean), line 27), no helper $\ell \in C_{\mathrm{ref}}$ can occupy `siteOf w y` at date $s(y)$ without having exited in an earlier block (already placed in `extra`!). Thus $E_i := C_{\mathrm{ref}}$ gives $|E_i| = c_b$ (for $t < j$) or $c_{b+1}$ (for $t > j$), matching `bill.deduct y` and yielding `Model.Discount` with $H'(t) = \mathrm{Slot.excluding}\;32\;\mathrm{slots}[t]\;\mathrm{cnt}_t / 2^{88}$.
              2. *First-cone site $y \in m_j$ ($t = g.\mathrm{first} = j$, block $b_{\mathrm{first}} = j / 4$, start $a_0 = 4 b_{\mathrm{first}}$, date $s(y) \in [j + 1, j + 9] \subseteq [a_0, a_0 + 12]$):* Let `earlier` be the set of prefix labels $\{\mathrm{pref}\;i' \mid y_{i'} \in m_j,\;i' < i\}$. Because `site` enumerates $m_j$ in increasing `a.rank` order (`Encoded.number`), `earlier.card = a.rank y`, and all labels in `earlier` are pairwise distinct (`oneMark`!) and cannot hit $y$ at $s(y)$ (`fresh`, since $y$ is an **unmatched nonhead** and same-date first markers are disjoint while lag $< 10$ prevents re-hitting within $m_j$!). Applying **`BandOrder.first_exclusion`** ([Uniform2752InteriorBandExclusion](../../src/Uniform2752InteriorBandExclusion.lean), line 64) with $C = C_{4 b_{\mathrm{first}}}$ ($|C| = c_{b_{\mathrm{first}}}$) and $|{\mathrm{exits}}| = d_{\mathrm{exit}, b_{\mathrm{first}}} \le e_{\mathrm{cap}}$ sets $E_i := \mathrm{firstExcluded}\;a_0\;s(y)\;C\;\mathrm{exits}\;\mathrm{earlier}$ and proves both $\forall \ell \in E_i,\;\mathrm{base}\;\ell = 0$ and
                 $$|E_i| \;\ge\; \bigl(\text{if } s(y) \le 4 b_{\mathrm{first}} + 10 \text{ then } c_{b_{\mathrm{first}}} \text{ else } c_{b_{\mathrm{first}}} - e_{\mathrm{cap}}\bigr) + a.\mathrm{rank}\;y \;=\; \mathrm{bill.deduct}\;y,$$
                 simultaneously discharging `orders.valid` at $y$ and the `deduct` premise of **`Encoded.grid_sweep`**!
              3. *Extra-arrival site $y \in Y_{\mathrm{arr}}$ (the $r$-th extra arrival of block $b$, $0 \le r < m_{\mathrm{blk}, b}$, at date $s(y) \in [4b, 4b+3]$):* Here $A_s = \mathrm{otherPar}(w_s, w.\mathrm{dir}\;s)$ satisfies `BandOrder.Ordinary`, so **`BandOrder.Ordinary.excludes`** excludes all $c_b$ entering centers $C_{4b}$, and distinctness of block-$b$ extra arrivals excludes the $r$ earlier block-$b$ arrivals $\{\mathrm{pref}\;i'\}$ ($r$ labels disjoint from $C_{4b}$ because none of them was centered at $4b$!). Thus $E_i := C_{4b} \cup \mathrm{earlierArr}_b$ has $|E_i| = c_b + r$ (giving numerator $(p_b - 32(c_b + r))$ over $2 \cdot 2048 \cdot m_{\mathrm{blk}, b}!$ via **`Arrival.law_bound`** for unforced blocks and **`Arrival.compulsory`** for compulsory blocks in [Uniform2752InteriorBandArrivalLaw](../../src/Uniform2752InteriorBandArrivalLaw.lean), lines 25 and 40).
              4. *Single-offset terminal guard site $y = \mathrm{gslot}_r \in Y_{\mathrm{guard}}(h, \Delta)$ at date $44$, site $w_{44} + \Delta_r$ ($\Delta_r \in J$):* Here $y$ sits at offset $\Delta_r \in \{\pm 512, \pm 513, \pm 1024\}$, so **`BandOrder.ending_exclusion`** ([Uniform2752InteriorBandExclusion](../../src/Uniform2752InteriorBandExclusion.lean), line 94) excludes all date-44 centers $C_{44}$ ($E_i := \emptyset$ already suffices for `deduct y = 0`!). Then **`Fanout.physical_bill`** ([Uniform2752InteriorBandPhysicalBill](../../src/Uniform2752InteriorBandPhysicalBill.lean), line 16) proves `bill.basic gslot_r + bill.exits gslot_r + L.transport (A_slots ∪ D_slots) (bill.upper gslot_r) gslot_r + 0 ≤ bill.price gslot_r`, and **`Rates.Cert.terminal`** ([Uniform2752InteriorBandCertRate](../../src/Uniform2752InteriorBandCertRate.lean), line 38) identifies `bill.price gslot_r` (divided by the $32$ inner site-scale in `Rates.finish`, `Uniform2752InteriorBandRates.lean:148`) with $g_{f_{11}}$, so `bill.Q gslot_r ≤ g_{f_{11}}`!
          This completes the proof of `orders.valid`.
     4. *Discharging `paid` and `Hyp.sel`, and applying `Encoded.grid_sweep`:*
        - For every site $y : \iota$, **`Fanout.physical_bill`** ([Uniform2752InteriorBandPhysicalBill](../../src/Uniform2752InteriorBandPhysicalBill.lean), line 16) together with **`Rates.Cert.covers`**, **`Rates.Cert.charge`** ([Uniform2752InteriorBandCertRate](../../src/Uniform2752InteriorBandCertRate.lean), lines 16–28) and `TransportCheck.FN` / `TransportCheckG.FG` discharges `paid : bill.basic y + bill.exits y + L.transport (A_slots ∪ D_slots) (bill.upper y) y + quote ≤ bill.price y`.
        - For every ordinary root $t \in A_{\mathrm{slots}} \cup D_{\mathrm{slots}}$, `Hyp.sel` holds by $D_t + O_{t+1} \le \mathrm{vmax}\;v \cdot \mathrm{count} / 65536$ when $t < j$, by **`Layout.priced_sel`** ([Uniform2752InteriorBandPricedSel](../../src/Uniform2752InteriorBandPricedSel.lean), line 16) when $j < t \le 35$, and by the end-tree recursion `Rates.complete` ([Uniform2752InteriorBandRates](../../src/Uniform2752InteriorBandRates.lean), line 35) when $36 \le t \le 43$.
        - Applying **`Encoded.grid_sweep`** ([Uniform2752InteriorBandGridSweep](../../src/Uniform2752InteriorBandGridSweep.lean), line 16) on `c.1 = false` — and **`Frame.sweep`** ([Uniform2752InteriorBandFrameSweep](../../src/Uniform2752InteriorBandFrameSweep.lean), line 27) with the 3-arc `Direct.Payment` $r(r-1)(r-2)/2048^3$ on `c.1 = true` — yields
          $$\mathrm{orders.amount} \;\le\; \Bigl(\prod_{t \in A_{\mathrm{slots}}} H'(t)\Bigr) \cdot \mathrm{fee}_{\mathrm{first}} \cdot \Bigl(\prod_{t \in D_{\mathrm{slots}}} H'(t)\Bigr) \cdot \Bigl(\prod_{y \in Y_{\mathrm{arr}}} \frac{\mathrm{bill.Q}\;y}{2048}\Bigr) \cdot \Bigl(\frac{g_{f_{11}}}{2048}\Bigr)^h.$$
     5. *Exact equality of block products to `pathW prog.w 0 τ.1 τ.2` and exact `Boundary.scale` bridge to `PhysicalStep.cost`:*
        - Partition $\prod_{t \in A_{\mathrm{slots}} \cup D_{\mathrm{slots}}} H'(t)$ and $\prod_{y \in Y_{\mathrm{arr}}} (\mathrm{bill.Q}\;y / 2048)$ across the 11 blocks $b = 0, \dots, 10$ (putting $1$ at $t = j$ and at $t = t_{\mathrm{free}}(d_\tau)$, matching `i = rel` and `clearBit free` in `Matrix.masks` / `Matrix.splitWith`). For each active step $s_b \to s_{b+1}$ of $\tau$, define the **unscaled** physical block transition weight $\mathcal{W}_b^{\mathrm{raw}}(s_b \to s_{b+1})$ to be the sum over all $(M_b, m_{\mathrm{blk}, b}, d_{\mathrm{exit}, b})$ realizing $s_b \to s_{b+1}$ (i.e., $c_{b+1} = c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b(d_\tau) - d_{\mathrm{exit}, b}$, $\mathrm{sideBit}(M_b, b) = f_{b+1} \bmod 2$, and $\mathrm{decide}(b < 9 \wedge (\mathrm{lo}_{\mathrm{prev}} = 0 \vee d_{\mathrm{exit}, b} > \mathrm{lo}_{\mathrm{prev}} + \mathrm{extra}\;k\;b)) = m_{\mathrm{exc}, b+1}$) of:
          (a) block $b$'s word-law bound from Step D ($z_{M_b} / M.\mathrm{law}$ in the core regime $c_b < k_{\mathrm{book}(b)} \wedge m_{\mathrm{blk}, b} < 5$, or the turn-bit survival polynomial $p.1 / 16^{c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b}$ in the tail regime), times
          (b) block $b$'s slot-exclusion product $\prod_{l=0}^3 (\text{slot factor of } 4b + l \text{ under } M_b \mathbin{\&} \sim\mathrm{free}_b)$, times
          (c) block $b$'s arrival factor from `Arrival.law_bound` / `Arrival.compulsory`, times
          (d) (at $b = b_{\mathrm{first}} = j / 4$ only) the first-cone factor $\mathrm{rate}_{s_b}(d_\tau) := \mathrm{prefixProb}(d_\tau) \cdot \mathrm{fee}_{\mathrm{first}} \le H_{\mathrm{phys}}\;f_b\;(\mathrm{index}\;b\;c_b)\;d_\tau$.
        - Because item 2 defined $\mathrm{prog.w}\;b\;s_b\;s_{b+1} := \mathcal{W}_b^{\mathrm{raw}}(s_b \to s_{b+1})$ directly (with **no** `Boundary.scale` multiplier in `prog.w`), unfolding `InteriorFoldRecur.pathW` over `Fin 11` gives **exact equality**:
          $$\prod_{b=0}^{10} \mathcal{W}_b^{\mathrm{raw}}(s_b \to s_{b+1}) \;=\; \prod_{b=0}^{10} \mathrm{prog.w}\;b\;s_b\;s_{b+1} \;=\; \mathrm{pathW}\;\mathrm{prog.w}\;0\;\tau.1\;\tau.2.$$
        - Simultaneously, let us verify explicitly by cases on $c_b$ vs $T.k := \mathrm{Boundary.centers}\;b$ why $w_{b, s_b}(x) := \mathcal{W}_b^{\mathrm{raw}}(s_b \to x) / \mathrm{Boundary.scale}\;b\;c_b$ (from item 3) satisfies both `PhysicalDate` `up` and `PhysicalStep.cost` (`sideCost` in [Uniform2752InteriorBandGroupAdvance](../../src/Uniform2752InteriorBandGroupAdvance.lean), lines 17–30):
          1. Since $\mathrm{Boundary.scale}\;b\;c_b = 16^{c_b - T.k} \ge 1 > 0$, $\mathrm{Boundary.scale}\;b\;c_b \cdot w_{b, s_b}(x) = \mathcal{W}_b^{\mathrm{raw}}(s_b \to x) = \mathrm{prog.w}\;b\;s_b\;x$ (and at $b = j / 4$, dividing by $\lambda$ gives `prog_λ.w b s_b x` with exact equality for `up`!).
          2. Fix compressed exit row $j_{\mathrm{idx}} \le T.l := \mathrm{Boundary.centers}(b + 1)$, mark bit $m_{\mathrm{adm}} : \mathrm{Bool}$, and side bit $t_{\mathrm{side}} : \mathrm{Bool}$. In `GroupAdvance.sideCost` (`GroupAdvance.lean:19`), summing over all active successor states $x$ with $\mathrm{index}\;(b+1)\;x.\mathrm{count.val} = \min(c', T.l) = j_{\mathrm{idx}}$, $x.\mathrm{exceeded} = m_{\mathrm{adm}}$, and $\mathrm{side}\;x = t_{\mathrm{side}}$ gives
             $$\mathrm{sideCost}\;w_{b, s_b}\;j_{\mathrm{idx}}\;m_{\mathrm{adm}}\;t_{\mathrm{side}} \;=\; \sum_{\substack{x : \min(c', T.l) = j_{\mathrm{idx}} \\ x.\mathrm{exceeded} = m_{\mathrm{adm}},\;\mathrm{side}\;x = t_{\mathrm{side}}}} \mathcal{W}_b^{\mathrm{raw}}(s_b \to x) \cdot \frac{16^{c' - T.l}}{16^{c_b - T.k}}.$$
             - **Case A ($c_b < T.k$, so `index b c_b = c_b` and $16^{c_b - T.k} = 16^0 = 1$):**
               - On the *core summands* ($m_{\mathrm{blk}, b} < 5$), each $(M_b, m_{\mathrm{blk}, b}, d_{\mathrm{exit}, b})$ with $c' = h_{\mathrm{raw}} = c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b - d_{\mathrm{exit}, b}$, $\min(h_{\mathrm{raw}}, T.l) = j_{\mathrm{idx}}$, and admission bit $m_{\mathrm{adm}}$ carries factor $16^{h_{\mathrm{raw}} - T.l} = K.\mathrm{ratio}^{h_{\mathrm{raw}} - M.l}$ times the mask-law ceiling `raw[M_b] / R.MASS` and the 4-slot exclusion product `Matrix.masks MK M c_b h_raw / (2^88)^4`, matching `Matrix.coreParts` ([Uniform2752InteriorBandMatrix](../../src/Uniform2752InteriorBandMatrix.lean), line 119) verbatim!
               - On the *tail summands* ($m_{\mathrm{blk}, b} \ge 5$), each $(M_b, m_{\mathrm{blk}, b}, d_{\mathrm{exit}, b})$ bounds $W_b \le 1$, slots by $\mathrm{cap} / (2^{88})^4$, and carries $16^{c' - T.l} / 1 = K.\mathrm{ratio}^{p.2 - T.l} / K.\mathrm{ratio}^{c_b - T.k}$ (since $c_b - T.k = 0$ in `Nat`!), matching `Core.tailCell` ([Uniform2752InteriorBandCore](../../src/Uniform2752InteriorBandCore.lean), lines 217–223) at row `min c_b T.k = c_b` verbatim!
             - **Case B ($T.k \le c_b \le \mathrm{before}\;b$, so compressed row `index b c_b = min c_b T.k = T.k`):**
               Every summand ($m_{\mathrm{blk}, b} \ge 0$) lies in the tail regime ($c_b \ge T.k$), bounds $W_b \le 1$ and slots by $\mathrm{cap} / (2^{88})^4$, and carries the exact ratio $16^{c' - T.l} / 16^{c_b - T.k} = K.\mathrm{ratio}^{p.2 - T.l} / K.\mathrm{ratio}^{c_b - T.k}$ of `Core.tailCell` at physical entering count $c = c_b$! Because `phys b fi.f mode T.k j_idx m_adm` defines the compressed tail row `T.k` as the maximum (bounded in `Core.tail`, `Core.lean:229`, by the nonnegative sum over all $c \in [T.k,\;\mathrm{before}\;b]$ and all $m_{\mathrm{blk}, b} \le 56$ with $(max\_site - 32 c)^m \le (max\_site - 32 T.k)^m$) over physical counts $c \in [T.k,\;\mathrm{before}\;b]$, `sideCost` at $c_b$ is bounded by `phys b fi.f mode (index b c_b) j_idx m_adm`, discharging `PhysicalStep.cost` in both cases!
          *(All `Boundary.scale` factors live solely inside `Inputs`'s `continuation p addr _ b s = scale b c_b * responseAt ...` — initialized at $\mathrm{scale}\;0\;c_0 = 1$ for $c_0 \le 28 < 29 = \mathrm{centers}\;0$ and absorbed at $b = 11$ by `Terminal.full : physGuard f_11 c_11 * 2^200 ≤ scale 11 c_11 * (qat (qvec v) (index 11 c_11)).1` — so `prog.init`, `prog.w`, `pathW`, and `prog.guard` themselves need zero external scale cancellation!)*
        - Finally, summing $(g_{f_{11}} / 2048)^h$ against the Step C `Column` prefactor $\sum_{h=0}^4 \sum_{\Delta \in J^h} \frac{N_{\mathrm{strict}}(c_{11}, h; \Delta)}{1020^{1 + c_{11} + h} \cdot h!} \cdot 2^{200}$ gives $\mathrm{prog.guard}\;s_{11}$, and multiplying by $\mathrm{prog.init}\;s_0$ from Step E(1) yields
          $$\Bigl(\mathrm{avg}\;\lambda a,\;\mathrm{avg}\;\lambda r,\;\sum_{x \in F(\tau)} \mathrm{descMass}\;k\;q\;x\;a\;r\Bigr) \cdot \bigl(u^q \cdot 2^{200}\bigr) \;\le\; \mathrm{prog.init}\;s_0 \cdot \bigl(\mathrm{pathW}\;\mathrm{prog.w}\;0\;\tau.1\;\tau.2 \cdot \mathrm{prog.guard}\;s_{11}\bigr) \;=\; \mathrm{prog.product}\;\tau \;=\; \lambda \cdot \mathrm{prog_\lambda.product}\;\tau.$$
          Dividing by $\lambda \ge 1$ discharges `BandProof.pay` for `prog_λ` on `price_λ x := price x / λ`. Together with `BandProof` (`inputs := matrixInputs k q c prev`, `prog := prog_λ`, `trace`, `checks`, `recur` from Theorem 3.1 + Theorem 4.1, `eval` from Theorem 4.1, `pay`), **`BandProof.bound`** ([Uniform2752InteriorBandProgramSound](../../src/Uniform2752InteriorBandProgramSound.lean), line 32) proves
          $$\mathrm{avg}\bigl(\lambda a,\;\mathrm{avg}\;((P\;k\;q).\mathrm{sched}\;\mathrm{selected}\;c\;a)\bigr) \;\le\; \lambda \cdot \mathrm{kernelCost}\;\mathrm{matrixKernel}\;k\;q\;c$$
          (recovering `Sound matrixKernel` directly when $\lambda = 1$, and `Sound_λ` at $\lambda = 257 / 256$ under the share handoff of [InteriorHandoff2752](InteriorHandoff2752.md)). $\square$

---

## 4. Leaf J3 — matrix evaluation and the 75-pair bound

### 4.1 Reference evaluator and optional acceleration

Use the existing definitions for the correctness proof.

```lean
def fastBandEval (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Option ℕ :=
  (matrixInputs k q c prev).roundedValue
```

The name retains the interface of the shard plan. The [pinned Lean 4.33.1 kernel](https://github.com/leanprover/lean4/blob/v4.33.1/src/kernel/type_checker.cpp#L715-L731) reduces Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft and Nat.shiftRight directly on suitable closed numeric arguments, subject to the kernel's size checks. The bit-by-bit cost estimate does not apply to those reductions. Keep [Core.fields](../../src/Uniform2752InteriorBandCore.lean), [Matrix.products](../../src/Uniform2752InteriorBandMatrix.lean) and [Price.unpackMax](../../src/Uniform2752InteriorBandPrice.lean). The last takes a Column and a list of prices and forms the packed sum before extracting lanes. No replacement equality lemmas for these functions are needed.

Keep Price.root as well. Nat.log2 has no entry in that reduction table. Its contribution and that of rootAux should be measured separately. (Isolated `lean -j1` `v4.33.1` `decide +kernel` micro-checks confirm `5,000` calls to `Nat.log2` on `1,000`-bit closed naturals run in `0.21 s` user CPU, and `5,000` 16-lane calls to `Core.fields` on `6,896`-bit closed naturals run in `2.31 s` user CPU vs `1.88 s` for `div`/`mod`; end-to-end 100-band shard timing and peak memory still require measurement through the shared build service.) A possible acceleration is to supply a candidate r and check a bracket. For n=0 return 1, as rootAux starts at hi=1. For n>0 and k≥1 check 1≤r and (r−1)^k < n ≤ r^k. The argument order is Price.root n k. For correctness put m=ceil(bitLength(n)/k). Initially lo=0 and hi=2^m satisfy lo^k < n ≤ hi^k since n < 2^bitLength(n) ≤ 2^(mk). Each midpoint test preserves the bracket and leaves a gap of at most half the old gap rounded up. After m steps the gap is at most one, so the fuel m+1 suffices. Strict increase on naturals identifies hi with the checked r. The k=0 case can always use the existing definition. A search for r must fall back to the reference on any failed check. Transcription of the bracket lemma is needed only if this optimization is selected.

A second possible optimization is sharing repeated calls to Rates.site, Price.price, Core.core, Core.tail and Matrix.toBlock within a shard. Use complete argument tuples as keys, including all varying constants. For each table maintain the invariant that every successful lookup returns the value of the original function at that key. Empty tables satisfy it vacuously. A hit uses the invariant. A miss computes the reference value and inserts it, preserving the invariant by splitting on key equality. Induction on the list of calls then gives the original result and the invariant for the returned tables. A precomputed slice table needs the same lookup theorem for every index, including default branches. These cache invariants, the evaluator built from them and its equality to fastBandEval are transcription items for a cached implementation. The reference proof has no cache premise. Explicitly, the generic cache combinators and complete-keyed `Price.price` / `Rates.rates` memoization check directly against `Uniform2752InteriorBandRates` on `main` as follows:

```lean
abbrev Memo (α β : Type) := List (α × β)

def Memo.Valid {α β : Type} (f : α → β) (m : Memo α β) : Prop :=
  ∀ k v, (k, v) ∈ m → v = f k

theorem Memo.valid_nil {α β : Type} (f : α → β) : Memo.Valid f [] := by
  intro _ _ h; cases h

theorem Memo.mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {m : Memo α β}, m.lookup k = some v → (k, v) ∈ m
  | [], h => nomatch h
  | (k', v') :: xs, h => by
      simp only [List.lookup] at h
      cases hbeq : (k == k')
      · rw [hbeq] at h
        exact List.mem_cons_of_mem _ (Memo.mem_of_lookup h)
      · rw [hbeq, Option.some.injEq] at h
        subst h
        have hk : k = k' := eq_of_beq hbeq
        subst hk
        exact List.mem_cons_self ..

def Memo.get {α β : Type} [BEq α] [LawfulBEq α] (f : α → β)
    (m : Memo α β) (k : α) : β × Memo α β :=
  match m.lookup k with
  | some v => (v, m)
  | none   =>
      let v := f k
      (v, (k, v) :: m)

theorem Memo.get_spec {α β : Type} [BEq α] [LawfulBEq α] (f : α → β)
    {m : Memo α β} (hm : Memo.Valid f m) (k : α) :
    (Memo.get f m k).1 = f k ∧ Memo.Valid f (Memo.get f m k).2 := by
  unfold Memo.get
  cases h : m.lookup k with
  | some v =>
      exact ⟨hm k v (Memo.mem_of_lookup h), hm⟩
  | none =>
      refine ⟨rfl, fun k' v' hmem => ?_⟩
      rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htl
      · rfl
      · exact hm k' v' htl

def Memo.map {α γ σ : Type} (step : α → σ → γ × σ) : List α → σ → List γ × σ
  | [], s      => ([], s)
  | a :: as, s =>
      let r1 := step a s
      let r2 := Memo.map step as r1.2
      (r1.1 :: r2.1, r2.2)

theorem Memo.map_spec {α γ σ : Type} (Inv : σ → Prop) (spec : α → γ)
    (step : α → σ → γ × σ)
    (hstep : ∀ a s, Inv s → (step a s).1 = spec a ∧ Inv (step a s).2) :
    ∀ (xs : List α) (s : σ), Inv s →
      (Memo.map step xs s).1 = xs.map spec ∧ Inv (Memo.map step xs s).2
  | [], s, hs => ⟨rfl, hs⟩
  | a :: as, s, hs => by
      obtain ⟨h1, hs1⟩ := hstep a s hs
      obtain ⟨h2, hs2⟩ := Memo.map_spec Inv spec step hstep as (step a s).2 hs1
      exact ⟨by simp [Memo.map, h1, h2], hs2⟩

def Memo.foldl {α β σ : Type} (step : β → α → σ → β × σ) : List α → β → σ → β × σ
  | [], b, s      => (b, s)
  | a :: as, b, s =>
      let r1 := step b a s
      Memo.foldl step as r1.1 r1.2

theorem Memo.foldl_spec {α β σ : Type} (Inv : σ → Prop) (spec : β → α → β)
    (step : β → α → σ → β × σ)
    (hstep : ∀ b a s, Inv s → (step b a s).1 = spec b a ∧ Inv (step b a s).2) :
    ∀ (xs : List α) (b : β) (s : σ), Inv s →
      (Memo.foldl step xs b s).1 = xs.foldl spec b ∧ Inv (Memo.foldl step xs b s).2
  | [], b, s, hs => ⟨rfl, hs⟩
  | a :: as, b, s, hs => by
      obtain ⟨h1, hs1⟩ := hstep b a s hs
      obtain ⟨h2, hs2⟩ := Memo.foldl_spec Inv spec step hstep as (step b a s).1 (step b a s).2 hs1
      simpa [Memo.foldl, List.foldl, h1] using And.intro h2 hs2

/-- Complete-argument key for `Price.price P T y` (including all fields of `P` and `T`). -/
abbrev PriceConstsKey := Nat × Nat × Nat × Nat × Nat × List Nat × Nat
abbrev ColumnKey      := Nat × Nat × List (List Nat × Nat)
abbrev TariffKey      := List Fee × List ColumnKey
abbrev PriceFullKey   := PriceConstsKey × TariffKey × List Nat

def toPriceConstsKey (P : Uniform2752InteriorBandPrice.Consts) : PriceConstsKey :=
  (P.alpha, P.prices, P.weight, P.unit, P.common, P.shape, P.cost)

def ofPriceConstsKey (k : PriceConstsKey) : Uniform2752InteriorBandPrice.Consts :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2⟩

def toTariffKey (T : Tariff) : TariffKey :=
  (T.fees, T.columns.map fun c => (c.count, c.shift, c.pairs))

def ofTariffKey (k : TariffKey) : Tariff :=
  ⟨k.1, k.2.map fun c => ⟨c.1, c.2.1, c.2.2⟩⟩

theorem ofTariffKey_toTariffKey (T : Tariff) : ofTariffKey (toTariffKey T) = T := by
  cases T with
  | mk fees cols =>
      simp only [toTariffKey, ofTariffKey, List.map_map]
      congr 1
      induction cols with
      | nil => rfl
      | cons c cs ih => cases c; simp [Function.comp, ih]

def evalPriceKey (k : PriceFullKey) : List Nat × Nat :=
  price (ofPriceConstsKey k.1) (ofTariffKey k.2.1) k.2.2

abbrev PriceCache := Memo PriceFullKey (List Nat × Nat)

def perFlagMemo (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs)
    (sel : List (List Nat)) (t flags : Nat) (mc : PriceCache) :
    (List Nat × (Nat × Nat)) × PriceCache :=
  let block := t / 4
  let stop := if t < I.j then t + 2 else min 46 (t + 10)
  let v := (List.range (stop - t)).map fun i => site K I sel (t + i) block flags false
  if t < I.j then
    let count := (v.filter (· ≠ 0)).length
    let a := (if count = 2 then [K.alpha / 2, K.alpha / 2]
      else [0, if count = 0 then 0 else K.alpha]) ++ List.replicate 8 0
    ((a, (Uniform2752InteriorBandRates.cdiv (vmax v * count * K.cost) K.unit, vmax v)), mc)
  else if t ≤ 35 then
    let x := v.getD 9 0 :: (List.range 7).map fun i => max (v.getD (8 - i) 0) (v.getD (9 - i) 0)
    let y := ((v.take 2) ++ x).map (max K.u)
    let pkey : PriceFullKey := (toPriceConstsKey P, toTariffKey (I.tariffOf (I.cover.getD t 0)), y)
    let r := Memo.get evalPriceKey mc pkey
    ((r.1.1, (r.1.2, vmax v)), r.2)
  else
    ((zero10, (complete K.cost K.unit (44 - t) (vmax (v.drop 2)) +
      Uniform2752InteriorBandRates.cdiv ((v.take 2).foldl (· + ·) 0 * K.cost) K.unit,
      vmax v)), mc)

def perMemo (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs)
    (sel : List (List Nat)) (t : Nat) (mc : PriceCache) :
    List (List Nat × (Nat × Nat)) × PriceCache :=
  if t = I.j then (List.replicate 8 (zero10, (K.cost, K.unit)), mc)
  else Memo.map (perFlagMemo K P I sel t) (List.range 8) mc

theorem perMemo_spec (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs) (sel : List (List Nat)) (t : Nat)
    {mc : PriceCache} (hmc : Memo.Valid evalPriceKey mc) :
    (perMemo K P I sel t mc).1 = per K P I sel t ∧
      Memo.Valid evalPriceKey (perMemo K P I sel t mc).2 := by
  unfold perMemo per
  by_cases htj : t = I.j
  · simp [htj, hmc]
  · simp only [if_neg htj]
    refine Memo.map_spec (Memo.Valid evalPriceKey) _
      (perFlagMemo K P I sel t) ?_ (List.range 8) mc hmc
    intro flags s hs
    unfold perFlagMemo
    by_cases hlt : t < I.j
    · simp [hlt, hs]
    · by_cases hle : t ≤ 35
      · simp only [if_neg hlt, if_pos hle]
        obtain ⟨hr, hs'⟩ := Memo.get_spec evalPriceKey hs _
        refine ⟨?_, hs'⟩
        rw [hr]
        simp only [evalPriceKey, ofPriceConstsKey, toPriceConstsKey, ofTariffKey_toTariffKey]
      · simp [hlt, hle, hs]

def stepMemo (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs)
    (S : State) (t : Nat) (mc : PriceCache) : State × PriceCache :=
  let r := perMemo K P I S.sel t mc
  (⟨if t ≤ 35 then S.sel ++ [zmax (r.1.map (·.1))] else S.sel, S.charges ++ [r.1.map (·.2)]⟩, r.2)

def ratesMemo (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs)
    (mc : PriceCache) : Rates × PriceCache :=
  let r := Memo.foldl (stepMemo K P I) (List.range 44) ⟨[], []⟩ mc
  (finish K I r.1.sel r.1.charges, r.2)

theorem ratesMemo_spec (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs) {mc : PriceCache}
    (hmc : Memo.Valid evalPriceKey mc) :
    (ratesMemo K P I mc).1 = Uniform2752InteriorBandRates.rates K P I ∧
      Memo.Valid evalPriceKey (ratesMemo K P I mc).2 := by
  unfold ratesMemo Uniform2752InteriorBandRates.rates
  have hfold := Memo.foldl_spec (Memo.Valid evalPriceKey)
    (Uniform2752InteriorBandRates.step K P I)
    (stepMemo K P I)
    (fun S t s hs => by
      obtain ⟨hp, hs'⟩ := perMemo_spec K P I S.sel t hs
      exact ⟨by simp [stepMemo, Uniform2752InteriorBandRates.step, hp], hs'⟩)
    (List.range 44) ⟨[], []⟩ mc hmc
  exact ⟨by dsimp only []; rw [hfold.1], hfold.2⟩
```
(The exact same `Memo.get_spec` + `Memo.map_spec` pattern wraps `Core.core`, `Core.tail`, and `Matrix.matrix` keyed by their full input tuples whenever Stage 3–4 memoization is enabled.)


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
   - `Uniform2752InteriorBandTariffs_q4..q28.lean` (25 files, one per load $q$): Prebinds the $\le 8$ distinct required coverages `c ∈ Wave.coverage q z_q u_q d_q` (`Tariff` records, just as `RatesCheck.lean:15-22` prebinds `T243..T250` for $q = 6$), reusing `TransportCheck.FN` and `TransportCheckG.FG` (`Transport.fast`) on `main`.
   - `Uniform2752InteriorBandHTable_q4..q28.lean` (25 files, one per load $q$, $\sim 35\;\mathrm{KB}$ each; overall raw share digits $\sim 536\;\mathrm{KB}$ across $26{,}394$ nonzero share vectors under [InteriorHandoff2752](InteriorHandoff2752.md)): The shared 208-sample literal H-table ($200$ tuned bands $\times 3 \times 7$ integers of $\le 224$ bits across $q = 4..28$), certified once per load $q$ with factor $\lambda \in \{1, 257/256\}$ (§3.3.2).
   - `Uniform2752InteriorBandMatrixSound.lean` contains matrixInputs, matrixKernel, recurTarget_of_some, fastBandEval, fastBandEval_sound and the BandProof instantiation. Add the §4.1 cache or bracket proofs only for optimizations actually used.

2. **Leaf band-evaluation shards**
   Partition the 75 pairs into 138 shards of at most 100 bands. The largest pair (0,21) has 241 bands, split as 100, 100 and 41. Run the reference (or §4.1 cached) evaluator on each shard, requiring every result to be `some y` before adding `y`. Explicitly, the option-preserving inductive shard accumulator and its soundness theorem (covering both the uncached reference `eval1 b u := (fastBandEval k q b.1 b.2, u)` at `σ = Unit`, `Inv _ := True`, and any §4.1 cached evaluator preserving `Inv`) are:

   ```lean
   def shardSumAux {α σ : Type} (eval1 : α → σ → Option Nat × σ) :
       List α → Nat → σ → Option Nat
     | [], acc, _      => some acc
     | b :: bs, acc, s =>
         let (oy, s') := eval1 b s
         match oy with
         | none   => none
         | some y => shardSumAux eval1 bs (acc + y) s'

   theorem shardSumAux_spec {α σ : Type} (Inv : σ → Prop)
       (fastEval : α → Option Nat) (eval1 : α → σ → Option Nat × σ)
       (heval : ∀ b s, Inv s → (eval1 b s).1 = fastEval b ∧ Inv (eval1 b s).2) :
       ∀ (bs : List α) (acc : Nat) (s : σ) (tot : Nat),
         Inv s → shardSumAux eval1 bs acc s = some tot →
           (∀ b ∈ bs, ∃ y, fastEval b = some y) ∧
           acc + (bs.map fun b => (fastEval b).getD 0).sum = tot
     | [], acc, _, tot, _, h => by
         simp only [shardSumAux, Option.some.injEq] at h
         exact ⟨(fun _ hm => nomatch hm), by rw [List.map_nil, List.sum_nil]; omega⟩
     | b :: bs, acc, s, tot, hs, h => by
         obtain ⟨hb, hs'⟩ := heval b s hs
         simp only [shardSumAux] at h
         cases hoy : (eval1 b s).1 with
         | none => simp [hoy] at h
         | some y =>
             simp only [hoy] at h
             have hrv : fastEval b = some y := hb.symm.trans hoy
             obtain ⟨hall, hsum⟩ := shardSumAux_spec Inv fastEval eval1 heval bs (acc + y) (eval1 b s).2 tot hs' h
             refine ⟨fun b' hb' => ?_, ?_⟩
             · rcases List.mem_cons.mp hb' with rfl | hmem
               · exact ⟨y, hrv⟩
               · exact hall b' hmem
             · rw [List.map_cons, List.sum_cons, hrv, Option.getD_some]
               omega
   ```
   Instantiating `shardSumAux_spec` at `fastEval := fun b => fastBandEval k q b.1 b.2` and `acc = 0` proves both `(bs.map fun b => matrixKernel k q b.1 b.2).sum = tot` and `∀ b ∈ bs, ∃ y, fastBandEval k q b.1 b.2 = some y` (the per-band premise of Theorem 4.1); in particular, a failed `none` result forces `shardSumAux = none` and can never be charged as `0` by `getD`.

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
