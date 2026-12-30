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
| **Plan 1 (Selected + 20-bit affine packed, pair-rounded)** | `Bands.cases selected`: **9,704** cases | `affineKernel` via `jointPairs` (§4.4) | `2,220,768,243` | **`2,224,520,771`** | **`2,121.468326`** | **`+14,713,277` ticks (`+14.031674` $\mu\mathrm{G}$)** | **Reuses all 553 `Uniform2752InteriorBand*` modules; 138 small shards ($\le 100$ bands/shard, $0$ MB hex literals, $< 1.0$ thread-hr total: $\le 0.4$ thread-hr across 138 leaf shards + $\le 0.6$ thread-hr across 55 shared/soundness modules)** |
| Plan 1b (Selected + 20-bit affine packed, per-case rounded) | `Bands.cases selected`: 9,704 cases | `affineKernel` via `Bands.joint_of_route` | `2,220,773,147` | `2,224,525,675` | `2,121.473002` | `+14,708,373` ticks (`+14.026998` $\mu\mathrm{G}$) | Same kernel, 9,704 `tick_of_nat` checks instead of 75 |
| Plan 2 (Fixed-limit `[1,2,3,6,12,q]`) | `InteriorFold.cases`: 21,114 cases | `InteriorFold.joint_of_route` | `2,235,444,995` | `2,239,197,523` | `2,135.465167` | `+36,525` ticks (`+0.034833` $\mu\mathrm{G}$) | **Rejected:** $402.8\times$ smaller margin; $\sim 130$ thread-hr scalar cost; $0$ `InteriorBand*` physical/sieve modules target `InteriorFold.cases` |
| Plan 3 (Selected + old unpacked scalar `xOf`) | `Bands.cases selected`: 9,704 cases | `Bands.joint_of_kernel` | `2,526,828,315` | `2,530,580,843` | `2,413.350184` | **$-291,346,795$ ticks ($-277.850184$ $\mu\mathrm{G}$, FAILS)** | **Rejected:** exceeds $4271/2$ by $277.85\;\mu\mathrm{G}$; unpacked `ValueCheck` literals take $\sim 10$ GB source |

**Conclusion of cheapest check:** **Plan 1** (`Bands.cases selected`, 9,704 cases, evaluated by the 20-bit affine 192-bit-lane packed kernel and summed once per $(k, q)$ pair via `jointPairs`) is the unique plan that closes both numerically under $J \le 4271/2$ (with **$14{,}713{,}277$ ticks = $14.031674\;\mu\mathrm{G}$** of slack) and within the Lean build-time and source-size gates while reusing all 553 `Uniform2752InteriorBand*` modules already proved on `main`.

### 1.2 Three-line bridge to `images2752_low_bill` and `images2752_low_bill_of_bands` (zero $9{,}704 \leftrightarrow 21{,}114$ bridge)

No case-by-case translation between `Bands.cases selected` (9,704 cases) and `InteriorFold.cases` (21,114 cases) is needed. Both `InteriorFold.joint_of_route` ([Uniform2752InteriorFoldRoute](../../src/Uniform2752InteriorFoldRoute.lean)) and `jointPairs` (§4.4 below; cf. [BandPort2752](BandPort2752.md) §2) invoke `joint_of_rows` ([Uniform2752InteriorFoldRows](../../src/Uniform2752InteriorFoldRows.lean)) directly on `Helpers.A, Helpers.B₁..B₄` and `spill_ceil`, producing a closed upper bound on $\mathrm{bill} = \mathrm{totalCost}\;\mathrm{exactRows}$.

From `interior_joint_ticks_2752 : 2 ^ 20 * bill ≤ 2224520771`, all top-level `hM1` consumers on `main` follow in three lines:

```lean
/-- Exact conclusion required by `SecurityClose2752.images2752_low_bill`
    (at `F = 1136, J = 4271/2, L = 1144`) and `Uniform2752SecurityInputsFold`. -/
theorem interior_joint_2752
    (h : 2 ^ 20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2224520771) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271 / 2 := by
  have h1 : Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2224520771 / 2 ^ 20 :=
    (le_div_iff₀ (by norm_num : (0 : ℚ) < 2 ^ 20)).mpr (by linarith)
  exact h1.trans (by norm_num : (2224520771 : ℚ) / 2 ^ 20 ≤ 4271 / 2)

/-- Simultaneous conclusion for `LowBalance2752.images2752_low_bill_of_bands`
    and `SecurityBands2752.images2752_security_of_bands`. -/
theorem interior_joint_bands_cap_2752
    (h : 2 ^ 20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2224520771) :
    2 ^ 20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 :=
  h.trans (by norm_num)
```

With grouped retain $F = 1136$ (`retain ≤ 1136 + 123/1000`, where $1016.573717 + 117.578906 = 1134.152623 \le 1136$) and `lateSum2752 : lateSum ≤ 1144` ([Uniform2752LatePort](../../src/Uniform2752LatePort.lean)):
1. `SecurityClose2752.images2752_low_bill` ([SecurityClose2752](../../src/SecurityClose2752.lean), lines 44–52) closes `hM1` at $(F, J, L) = (1136, 4271/2, 1144)$ with $14.031674\;\mu\mathrm{G}$ interior margin below $J = 4271/2$ and $296\;\mu\mathrm{G}$ retain margin below $F \le 1432$ (total `hM1` slack $310.031674\;\mu\mathrm{G} = 325{,}091{,}821$ ticks below $F + J + L \le 4711.5$).
2. Every one of the 9,704 affine case numerators also satisfies $y_{k,q,c} \le \mathrm{xOf}(\mathrm{bandsAt}\;k\;q)\;c$ (verified across all 9,704 cases by `Uniform2754WorkerThreeInteriorCheap.py`, worst nonzero ratio $941{,}740\;\mathrm{ppm} < 1$), so `Certified affineKernel` ([Uniform2752InteriorBandAssembly](../../src/Uniform2752InteriorBandAssembly.lean), lines 22–24) also holds if desired, though `jointPairs` does not even need `Certified`.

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
   - `compulsoryArr : Option (Fin 44 × Fin q)` (if First Lemma 1a lands in the all-zero oriented-turn case where the near endpoint is $A_{j+z+1}$ and its chosen label actually arrives at $j+z+1$, record $(j+z+1, \ell)$ here and omit $\ell$ from `extraArr ⟨j+z+1, _⟩`; otherwise `none`).
3. **First-sibling depth-9 witness at $j$:**
   - `largeArcs : Finset Sieve.Large.Arc` (the inclusion-minimal subset $A \subseteq \mathrm{Sieve.Large.pool}\;f\;p\;(j+1)$ of occupied ages $0, \dots, 5$ produced canonically by `Sieve.Large.route` in [Uniform2752InteriorBandSieve](../../src/Uniform2752InteriorBandSieve.lean), line 51; `Arc = Fin 6 × Fin 33`, which carries `DecidableEq` and `Fintype`).
   - `smallSeq : InjTuple 28 Sieve.Small.Marker` (the ordered distinct tuple $q_{\mathrm{sm}} \in \mathrm{Sieve.Small.supported}\;k_A\;(\mathrm{occupied}\;f\;p\;(j+1))$ of length $k_A = x.\mathrm{smallSeq}.1.\mathrm{val} \le q - |A| \le 28$, where `Marker = Fin 3 × Fin 257` carries `DecidableEq` and `Fintype`).
   - `nearCase : Fin 11` (`0` = no occupied retained endpoint of $A$ at $2^z$; `1 + f` for $0 \le f \le 8$ = first oriented `1`-turn at offset $f \le z$ freeing the ordinary $X$ or $O$ request; `10` = first `1`-turn at $z+1$ freeing $D$, or all-zero at $A_{j+z+1}$).
4. **Ordinary-slot monomial choices for $t \in \mathrm{Fin}\;44$:**
   - At each turn $t \in \{0, \dots, 43\}$, an ordinary choice tag `ordChoice : Fin 44 → OrdTerm` where
     ```lean
     inductive OrdTerm : Type
       | unit                                -- resolved slot, t = j, or freed request
       | direct                              -- singleton {D_t}
       | outer                               -- singleton {O_{t+1}}
       | earlyPoly (m : { s : Finset EarlyKey // s.card ≤ 4 }) (idx : Fin 64)
           -- t ∈ (j, 35], m.1 ⊆ maximal-thinned outer-child markers, |m.1| ≤ 4,
           -- idx disambiguates polynomial summand (J, v) ∈ Words.polynomial K q left
       | lateTree (m : Finset Cover.EndTree.Mark)
           -- t ∈ [36, 43], m ∈ Cover.EndTree.forest (44 - t) b
       deriving DecidableEq
     ```
     Since `EarlyKey` (`Fin 7 × Fin 129`, ages $0..6$ and positions $0..2^i$) and `Cover.EndTree.Mark` (`Fin 9 × Fin 257`) carry `DecidableEq` and `Fintype`, restricting `lateTree` to `{ m : Finset Cover.EndTree.Mark // ∃ h ∈ Finset.Icc 1 8, ∃ b ∈ ({0, 1} : Finset ℕ), m ∈ Cover.EndTree.forest h b }` gives `Fintype OrdTerm` via `Finset.biUnion` + `Subtype.fintype`.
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

On a draw $(a, r) \in \mathrm{Bucket}\;q \times \mathrm{Ticket}$ with $4 \le q \le 28$, let $p = \mathrm{Event.tapes}\;k\;a$, $w = \mathrm{Event.path}\;k\;r$, $u_{\mathrm{dig}} = \mathrm{Event.digits}\;a$, $v_{\mathrm{dig}} = \mathrm{Event.targetDigits}\;r$, and let $f_j = \mathrm{Near.frame}\;w\;j$ oriented at `Sibling w j`. Define `Realized (x : Desc k q) (a : Bucket q) (r : Ticket) : Prop` as the conjunction of:

1. **Unique failure date and exact runs:** `x.date.val = InteriorFold.deepDate k a r`, and `x.initCenters`, `x.blockCenters`, `x.blockExits`, `x.unresMask` equal the exact center sets, exit counts, and 4-bit `Cover.Unres` masks of $(p, w, u_{\mathrm{dig}}, v_{\mathrm{dig}})$.
2. **Canonical depth-9 large-marker thinning and branch:** `x.largeArcs = (xs_min).toFinset` where `xs_min` is the unique sorted inclusion-minimal list of `Sieve.Large.pool f_j p (j+1)` returned by `Sieve.Large.enumerate` (`Sieve.Large.route` in [Uniform2752InteriorBandSieve](../../src/Uniform2752InteriorBandSieve.lean), line 51), and `x.triple = decide (xs_min ∈ Sieve.Large.triples)`.
3. **First-cone small-marker list:** If `x.triple = true`, then `x.smallSeq.1.val = 0`. If `x.triple = false`, let $A = x.\mathrm{largeArcs}$ and let $k_A = a_{\mathrm{first}}.k\;A$ and $c_A$ be the fixed legal length and gap budget assigned to $A$ by the load-$q$ `FirstLists` catalog (`FirstLists.physical` in [Uniform2752InteriorBandEncodedCover](../../src/Uniform2752InteriorBandEncodedCover.lean), line 16, where $k_A = 0 \vee 8(k_A - 1) < c_A$ and $k_A \le q - |A|$); then `x.smallSeq.1.val = k_A` and `q_sm := x.smallSeq.2.1` lies in `Sieve.Small.supported k_A (Sieve.Small.occupied f_j p (j+1))` with every entry satisfying `Sieve.Small.inside`. Define the local first-cone rational weight
   $$\mathrm{firstCoeff}(x) \;:=\; \begin{cases} 1 & \text{if } x.\mathrm{triple} = \mathrm{true}, \\[4pt] \dfrac{\prod_{d < k_A} \mathrm{Sieve.Small.weight}(\mathrm{gaps}\;A,\;q_{\mathrm{sm}}(d))}{\mathrm{Sieve.Small.denominator}\;c_A\;k_A} & \text{if } x.\mathrm{triple} = \mathrm{false}. \end{cases}$$
4. **Near-endpoint sharing rule (First Lemma 1a):** Let $z_{\mathrm{near}} \in \mathrm{Option}\;(\mathrm{Fin}\;6)$ be the unique age $z \in \{0, \dots, 5\}$ (if any; large right endpoints at $x = 2^z$ nest, so an inclusion-minimal set $A$ contains at most one!) such that $(z, 2^z) \in A$. (Small endpoints at $x \in \{0, 2^{6+i}\}$ were already excluded by `Sieve.Small.inside`!)
   - If `z_near = none`, no slot is freed (`freeSlot = none`), `x.compulsoryArr = none`, and `x.nearCase = 0`.
   - If `z_near = some z`, inspect the first $z + 2$ oriented target bits after $j$ (`ob w j 0, …, ob w j (z+1)`):
     - If the first `1` occurs at $f < z$, it singles out slot $t_{\mathrm{free}} = j + 1 + f$ whose outer-child $X$-entry at age $z - 1 - f$ coincides with the near marker (`Near.first_X` in [Uniform2752InteriorFoldNearXGlue](../../src/Uniform2752InteriorFoldNearXGlue.lean), line 91); set `freeSlot = some (j + 1 + f)`, `x.compulsoryArr = none`.
     - If the first `1` occurs at $f = z$, the near marker equals `siteO w (j + z)` (`Near.first_O` in [Uniform2752InteriorFoldNear](../../src/Uniform2752InteriorFoldNear.lean)); set `freeSlot = some (j + z)`, `x.compulsoryArr = none`.
     - If the first `1` occurs at $f = z + 1$, the near marker equals `siteD w (j + z + 1)` (`Near.first_D`); set `freeSlot = some (j + z + 1)`, `x.compulsoryArr = none`.
     - If all $z + 2$ oriented bits are `0`, the near marker equals $A_{j+z+1} = \mathrm{otherPar}(w.\mathrm{site}(j+z+1), w.\mathrm{dir}(j+z+1))$ (`Near.first_A`); `freeSlot = none`, and let $\ell_0 \in \mathrm{Fin}\;q$ be the least label occupying that marker (`x.siteWitness`). If $\ell_0$ takes bit $!(w.\mathrm{dir}(j+z+1))$ (so $\ell_0$ arrives at center at $j+z+2$), `x.compulsoryArr = some (⟨j+z+1, _⟩, ℓ_0)` and `x.extraArr ⟨j+z+1, _⟩` is a permutation of the remaining extra arrivals $E_{j+z+1}(a, r) \setminus \{\ell_0\}$; otherwise (immediate exit of $\ell_0$), `x.compulsoryArr = none` and `x.extraArr ⟨j+z+1, _⟩` is a permutation of $E_{j+z+1}(a, r)$.
   - At every other turn $s \neq j+z+1$, `x.extraArr s` is a permutation of the full set $E_s(a, r)$ of extra arriving labels at turn $s$.
5. **Ordinary slots $t \in \{0, \dots, 43\}$:**
   - If $t = j$, or `freeSlot = some t`, or $\neg \mathrm{Cover.Unres}\;p\;w\;u_{\mathrm{dig}}\;v_{\mathrm{dig}}\;t$, then `x.ordChoice t = .unit` and $\mathrm{ordCoeff}(x, t) := 1$.
   - If $t < j$ and $\mathrm{Unres}\;t$ (note $t$ cannot be `freeSlot` because every `freeSlot` satisfies $t_{\mathrm{free}} \ge j$; the only case with $t_{\mathrm{free}} = j$ is `first_O` at $z = 0$, which is already handled under $t = j$), then `x.ordChoice t ∈ {.direct, .outer}` is occupied on $(p, w)$ ($D_t$ for `.direct`, $O_{t+1}$ for `.outer`) with $\mathrm{ordCoeff}(x, t) := 1$.
   - If $j < t \le 35$, `freeSlot ≠ some t`, and $\mathrm{Unres}\;t$: either `x.ordChoice t = .direct` with $D_t$ occupied ($\mathrm{ordCoeff} = 1$), or `x.ordChoice t = .outer` with $O_{t+1}$ occupied ($\mathrm{ordCoeff} = 1$), or ($\neg \mathrm{Visited}\;D_t \wedge \neg \mathrm{Visited}\;O_{t+1}$ — or even unconditionally as a nonnegative indicator sum, since $D + O + \mathrm{outerPoly} \ge 1$!) `x.ordChoice t = .earlyPoly m idx` where $m \subseteq U_t$ ($U_t$ the maximal-interval-thinned occupied outer-child markers of slot $t$, omitting the two age-7 endpoints when $t = 35$), $|m| \le 4$, and the `idx`-th entry $(J, v)$ of `Words.polynomial TK q (Wave.required q z_q u_q d_q t)` represents $m$ with $\mathrm{ordCoeff}(x, t) := (v : \mathbb{Q}) / \mathrm{TK.weight}$.
   - If $36 \le t \le 43$, `freeSlot ≠ some t`, and $\mathrm{Unres}\;t$: either occupied `.direct` ($1$), occupied `.outer` ($1$), or `x.ordChoice t = .lateTree m` where $m \in \mathrm{Cover.EndTree.forest}\;(44 - t)\;(1 - (w.\mathrm{dir}\;43).\mathrm{toNat})$ has every mark occupied on $(p, w)$ with $\mathrm{ordCoeff}(x, t) := 1$.
6. **Least site witnesses and canonical minimal noncenter guard set:**
   - `x.siteWitness` assigns to each active site of `x.largeArcs`, `x.smallSeq`, and `x.ordChoice` the least $\ell \in \mathrm{Fin}\;q$ occupying that site at its date.
   - Let $C_{44}(a, r) \subseteq \mathrm{Fin}\;q$ be the set of helpers at center $w_{44}$ at date 44. By `Event.regular` on `interiorD`, `Masks.Guard` holds at date 44, so by `GuardMask.guard_select` ([Uniform2752InteriorFoldGuardMask](../../src/Uniform2752InteriorFoldGuardMask.lean), line 85) the family
     $$\mathcal{H}(a, r) \;:=\; \bigl\{\, H \subseteq (\mathrm{Fin}\;q) \setminus C_{44}(a, r) \;\big|\; \mathrm{GuardMask.union}\;\mathrm{end}_a\;\mathrm{end}_r\;(C_{44}.\mathrm{toList} \mathbin{++} H.\mathrm{toList}) = 15 \,\bigr\}$$
     is nonempty. Define $H_{\min}(a, r) \in \mathcal{H}(a, r)$ to be the **unique** element minimizing $|H|$, breaking ties by the lexicographic order on `Finset (Fin q)` (`Finset.Colex` / sorted list comparison). Then $|H_{\min}(a, r)| \le 4$, and `Realized` requires `x.guardPerm` to be one of the $|H_{\min}(a, r)|!$ permutations of $H_{\min}(a, r)$.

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
1. **Exit bound:** On `Helpers.A k q a r`, every block's exiting center runs come from distinct helpers in `Fin q` (a diverging center run has displacement $d_1 = \pm 1$ and $d_{r+1} = 2 d_r + \delta$ with $|\delta| \le 1$, so $1 \le |d_r| \le 15 < 2049$ throughout the 4-turn block; hence no label exits twice in one block), so `exits9 x b ≤ q` for all $b \in \mathrm{Fin}\;9$. By `adjusted_bound` ([Uniform2752InteriorBandPartition](../../src/Uniform2752InteriorBandPartition.lean), line 60), `adjusted k (exits9 x) ≤ q`.
2. **Date range (`j ∈ dates k x.triple`):** By `InteriorFold.deepDate_spec` ([Uniform2752InteriorFoldDom](../../src/Uniform2752InteriorFoldDom.lean), line 69), $1 \le j \le 27$. For `x.triple = false`, `dates k false = Ico 1 28`, so $j \in \mathrm{dates}\;k\;\mathrm{false}$ immediately. For `x.triple = true`, `dates k true = Ico (5 - k.val) 28`, so we need $5 - k.\mathrm{val} \le j$. By `Sieve.Large.triples` ([Uniform2752InteriorBandTriples](../../src/Uniform2752InteriorBandTriples.lean), line 14), every complete triple contains the central age-$1$ arc `(1, 1)`, so some helper $\ell$ occupies a first marker of age $i = 1$, which sits at date $s = j + 1 + 1 = j + 2$. At any date $s$ while $16 \cdot 2^k \cdot 2^s \le 1024$ (i.e., $s \le 6 - k$), every helper starts in $[0, 16 \cdot 2^k)$ and after $s$ steps of $2x + b$ lies in $[0, 16 \cdot 2^k \cdot 2^s) \subseteq [0, 1024)$, whereas in the unreflected initial prefix the sibling-frame marker $2^s w_0 + 1024 + [0, 2^s]$ modulo $2049$ lies in $[1024, 2048]$ (`Uniform2752InteriorBandDates` / `BandCover2752` §3). Hence an occupied marker at date $s$ requires $s \ge 7 - k$, so $j + 2 \ge 7 - k.\mathrm{val}$, i.e., $j \ge 5 - k.\mathrm{val}$. Thus `(descKey x).Valid k q` holds. $\square$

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
1. **Deterministic coordinates of `Realized x a r`:** The failure date $j = \mathrm{deepDate}\;k\;a\;r \in [1, 27]$ (`deepDate_spec`), the center runs/counts/exits/unresolved masks, the canonical inclusion-minimal depth-9 arc set $A = (\mathrm{xs}_{\min}).\mathrm{toFinset}$ and branch bit `triple = decide (xs_min ∈ triples)` (`Sieve.Large.route` applied to ` ¬ Immediate p w j` from `First`), the near-endpoint sharing case `nearCase`, `freeSlot`, and `compulsoryArr` (determined by the unique retained right endpoint $(z, 2^z) \in A$, the target bits `ob w j 0..z+1`, and the least label at $A_{j+z+1}$), the distinct extra-arrival sets $E'_s(a, r)$ ($E_s \setminus \{\ell_0\}$ at a compulsory arrival, $E_s$ elsewhere, $|E'_s| = m_s \le 14$), and the canonical minimal noncenter guard witness set $H_{\min}(a, r)$ ($|H_{\min}| = h \le 4$, via `GuardMask.guard_select`) are all **uniquely determined** by $(a, r)$. Moreover, once the first small-marker tuple and the ordinary-slot monomials are chosen, `siteWitness` (taking the least occupying helper in `Fin q` per active site) is also uniquely determined.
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
   - *Case 4c ($j < t \le 35$, `freeSlot ≠ some t`, and $\mathrm{Unres}\;t$):* If `Visited p t (siteD w t)` or `Visited p (t+1) (siteO w t)`, then `.direct` or `.outer` contributes $\ge 1$. Otherwise `¬ Visited D_t ∧ ¬ Visited O_{t+1}` holds. By **`Cover.covered_cells`** ([Uniform2752InteriorBandWaveCoverage](../../src/Uniform2752InteriorBandWaveCoverage.lean), line 32) instantiated with the load-$q$ cyclic book `Books.book_q`, the number $n$ of depth-8 cells blocked by outer-child markers (excluding the two age-7 endpoints when $t = 35$) satisfies `left := Wave.required q z_q u_q d_q t ≤ n`. Maximal-interval thinning ([Uniform2752InteriorBandThin](../../src/Uniform2752InteriorBandThin.lean)) produces an antichain $U_t$ of occupied markers whose weights $w(x) \in \{1, 2, 4, 8, 16, 32, 64, 128\}$ satisfy `(U_t.filter (w · = b)).card ≤ W b` and `left ≤ ∑_{x ∈ U_t} w x`. Together with the `decide +kernel` length check `Words.complete TK q left = true` (`TariffLength1..4` on `main`), **`Words.polynomial_cover`** ([Uniform2752InteriorBandPolyCover](../../src/Uniform2752InteriorBandPolyCover.lean), line 16) proves $1 \le \sum_{(m, \mathrm{idx})} (v : \mathbb{Q}) / \mathrm{TK.weight} \le \sum_{\tau \in \mathcal{O}_t} \mathrm{ordCoeff}(\tau)$.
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

## 3. Leaf J2 — `BandProof` Construction, Fixed `affineKernel`, Universal `RecurTarget`, `Ends`, `MixFit`, `EntryFit`, and Whole-Fiber `pay`

This section closes every gap listed under **J2** in [WrittenCoverage2752](WrittenCoverage2752.md): it fixes the `Kernel` `f := affineKernel`, defines the per-band `Inputs`, finite `State`, `Program State`, and `trace : Desc k q → Program.Trace State 11`, proves `RecurTarget`, `Ends`, `MixFit (2^224)`, `EntryFit (2^80)`, and `PhysicalProgram.physical_program` (`checks`), and proves the whole-fiber `pay` inequality discharging `DrawPaid P affineKernel` and `paidSound P` ([BandPort2752](BandPort2752.md) §2).

### 3.1 Packed-to-sparse `unpack`, `unpackedInputs`, and fixed `affineKernel`

Let `WIDTH := 192`, `QBITS := 80`, `DEN := 2^80`, `FRONT := 2^224`, and `DIGIT := 2^192 - 1`. In the 20-bit affine packed representation (`Uniform2754WorkerThreeInteriorCheap.py`, lines 339–349), one block-flag matrix has type

```lean
structure PackedMat where
  k      : ℕ       -- entering row count: 29 at book 0, 8 at book 1, 5 at books 2..3
  n      : ℕ       -- exit column count l + 1: 8 at book 0, 5 at books 1..3
  tags   : ℕ       -- 1 if ¬(0 < lo ∧ lo < hi), else 2
  marked : Bool    -- decide (lo = 0)
  clear  : ℕ       -- WIDTH-bit lanes for left child (2f % 8)
  setbit : ℕ       -- WIDTH-bit lanes for right child ((2f + 1) % 8)
  tail   : ℕ       -- WIDTH-bit lanes for max child
```

Define lane extraction and sparse unpacking into `Uniform2752InteriorBandValue.Op` ([Uniform2752InteriorBandValue](../../src/Uniform2752InteriorBandValue.lean), line 29; cf. `unpack` in `Uniform2754WorkerThreeInteriorCheapCheck.py`, lines 90–106):

```lean
def lane (word i : ℕ) : ℕ := (word >>> (192 * i)) &&& (2 ^ 192 - 1)

def unpackRow (pm : PackedMat) (c : ℕ) : List Entry :=
  (List.range pm.n).filterMap fun h =>
    let idx0 := (c * pm.tags + 0) * pm.n + h
    let a0 := lane pm.clear idx0
    let b0 := lane pm.setbit idx0
    let t0 := lane pm.tail idx0
    let (a, b, t, x, y, z) :=
      if pm.tags = 1 then
        if pm.marked then (0, 0, 0, a0, b0, t0) else (a0, b0, t0, 0, 0, 0)
      else
        let idx1 := (c * pm.tags + 1) * pm.n + h
        (a0, b0, t0, lane pm.clear idx1, lane pm.setbit idx1, lane pm.tail idx1)
    if a = 0 ∧ b = 0 ∧ t = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 then none
    else some ⟨h, a, b, t, x, y, z⟩

def unpack (pm : PackedMat) : Op :=
  (List.range pm.k).map (unpackRow pm)
```

For each $(k, q, c, \mathrm{prev})$ with $u = 16 \cdot 2^{k.\mathrm{val}}$, $c = (\mathrm{triple}, e, j)$, let `prices := Rates.rates RK PK (bandRateInputs k q c)` ([Uniform2752InteriorBandRates](../../src/Uniform2752InteriorBandRates.lean)), let `packedMatrix` compute `PackedMat` via `core_fast`, `split_fast (bits := 20)`, and `tail_fast` (§3.3.3 below), let `terminalVec (g : ℕ) : Vec` compute the strict-growth guard ceiling vector (`terminal(g, private := false)`, lines 89–98 of `Uniform2754WorkerThreeInteriorCheap.py`), and let `firstMixRows` compute `FirstTerms.firstTerms` ([Uniform2752InteriorBandMixRows](../../src/Uniform2752InteriorBandMixRows.lean)) at $b = j / 4$ (`[]` at $b \ne j / 4$). Assemble `unpackedInputs (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Inputs` ([Uniform2752InteriorBandProgram](../../src/Uniform2752InteriorBandProgram.lean), line 12):

```lean
def unpackedInputs (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Inputs where
  den     := 2 ^ 80
  front   := 2 ^ 224
  T0      := terminalVec (prices.guard.getD 0 0)
  T4      := terminalVec (prices.guard.getD 1 0)
  blocks  := ((List.range 11).reverse).map (unpackedBlock k q c prev prices)
  initial := (List.range 29).map (Boundary.binomial (16 * 2 ^ k.val) q)

/-- Fixed kernel for J2 and J3 across all 75 (k, q) pairs. -/
def affineKernel : Kernel :=
  fun k q c prev => ((unpackedInputs k q c prev).roundedValue).getD 0
```

Crucially, `unpackedInputs.roundedValue` is **never reduced by `decide +kernel`**: in §4.1 we prove universally that whenever the fast 192-bit-lane evaluator `cheapEval k q c (previous k q c)` returns `some y`, `(unpackedInputs k q c (previous k q c)).roundedValue` equals `some (affineKernel k q c (previous k q c))` (discharging `BandProof.eval`) **and** `affineKernel k q c (previous k q c) ≤ y` (discharging `PairBound`).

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

### 3.3 Proofs of `Ends`, `MixFit (2^224)`, and `EntryFit (2^80)` on `unpackedInputs`

#### 3.3.1 `Ends (16 * 2^k.val) q (unpackedInputs k q c prev) physGuard`

Use **`Uniform2752InteriorBandShape.ends_of`** ([Uniform2752InteriorBandShape](../../src/Uniform2752InteriorBandShape.lean), line 106):
1. `blocks.length = 11`: immediate from `List.length_map` and `List.length_reverse` on `List.range 11`.
2. `MixRows`: at the unique block $b = j / 4$ (`10 - idx = j / 4`) with `B.first = true`, `FirstTerms.firstTerms` ([Uniform2752InteriorBandMixRows](../../src/Uniform2752InteriorBandMixRows.lean), line 56) is called with `k_c = Boundary.centers b` (`29` at $b = 0$, `7` at $b = 1$, `4` at $b \ge 2$) and `before = min (W.sizes(book)[1]) 28` (`28` at $b = 0$, `18` at $b = 1$, `12` at $b \ge 2$). At $b = 0$, `¬(29 ≤ 28)` produces `List.range 29` of length $29 = \mathrm{width}\;0$. At $1 \le b \le 10$, `centers b ≤ before` produces `(List.range (centers b)) ++ [folded_tail]` of length $\mathrm{centers}\;b + 1 = \mathrm{width}\;b$. Thus `fi.mix.length = width (10 - idx)` holds for every flag at `B.first = true`.
3. `Initial`: `(List.range 29).map (binomial u q)` has length $29$ and entry `binomial u q c` for all $c \le 28$.
4. `Terminal` (`T0` and `T4`): For flag $f \in \{0, 4\}$, let $g_f = \mathrm{prices.guard}[f / 4] \in [18, 174]$ be the upper price cap on a single selected noncenter guard label (`Rates.rates`). On any draw with $c \le 12$ centers at date 44, §2.4(1) proved that every one of the $h!$ permutations $(\pi_0, \dots, \pi_{h-1})$ of the canonical minimal noncenter guard set $H_{\min}(a, r)$ ($0 \le h \le 4$) exhibits **strict OR-growth** at every step onto union $15$, and §2.4(2) (`Near.sep44`, `Near.sep45`) proved that the 6 noncenter guard columns $J = \{\pm 512, \pm 513, \pm 1024\}$ are untouched by any retained date-44 or date-45 $X$-marker. By **`GuardMask.cnt_stages`** ([Uniform2752InteriorFoldGuardMask](../../src/Uniform2752InteriorFoldGuardMask.lean)) restricted at each noncenter step from full OR-convolution `i ||| m = z` to strict growth `i ||| m = z ∧ (m &&& ~~~i) ≠ 0` (`guard_counts(false)` in `Uniform2754WorkerThreeInteriorCheap.py`, lines 48–86, cross-checked by subset Möbius inversion in `Uniform2754WorkerThreeInteriorCheapCheck.py`, lines 28–86), the physical guard factor at entering center count $c \le 12$ satisfies
   $$\mathrm{physGuard}\;f\;c \;\le\; \sum_{h=0}^{4} \frac{N_{\mathrm{strict}}(c, h) \cdot g_f^h}{1020^{1 + c + h} \cdot h! \cdot 2048^h}.$$
   Since `terminalVec g_f` sets $v_c = \lceil (\text{RHS}) \cdot 2^{200} \rceil$ for $c < 4$, $v_4 = \max_{0 \le j \le 8} \lceil v_{4+j} / 16^j \rceil$, and marked coordinate $0$, we have `v.length = 5 = width 11`, `(v[index 11 c]).2 = 0`, and $\mathrm{physGuard}\;f\;c \cdot 2^{200} \le v_c \le 16^{c - \min(c, 4)} \cdot (v[\min(c, 4)]).1 = \mathrm{scale}\;11\;c \cdot (\mathrm{qat}(\mathrm{qvec}\;v)\;(\mathrm{index}\;11\;c)).1$.

#### 3.3.2 `MixFit (2^224)` on the first-date block $b_{\mathrm{first}} = j / 4$

Define the physical first-date rate table $H_{\mathrm{phys}} : \mathbb{N} \to \mathbb{N} \to \mathbb{N} \to \mathbb{Q}$ at compressed index $c_{\mathrm{idx}} < \mathrm{width}\;b_{\mathrm{first}}$ as the maximum over physical entering counts $c \le \mathrm{before}(b_{\mathrm{first}})$ ($\mathrm{before} \in \{28, 18, 12\}$, covering all counts reachable under `Helpers.A`) with $\min(c, \mathrm{centers}\;b_{\mathrm{first}}) = c_{\mathrm{idx}}$ of the physical first-root + near-sharing price at $(f, c, d)$ ($0$ for $c_{\mathrm{idx}} \ge \mathrm{width}\;b_{\mathrm{first}}$ or $d \ge 13$). We prove $H_{\mathrm{phys}}\;f\;c_{\mathrm{idx}}\;d \le ((\mathrm{fi.mix.getD}\;c_{\mathrm{idx}}\;[]).\mathrm{getD}\;d\;0 : \mathbb{Q}) / 2^{224}$:

1. **Triple branch (`c.1 = true`):** Only the 3 complete triples (`Sieve.Large.triples`) contribute, with $k_A = 0$ small sites and remaining donor pool $r = \mathrm{prices.front}[f] - c_{\mathrm{cap}}$ (or $r + \text{deduct}$). Each triple uses 3 distinct large helper labels (`oneMark`), costing at most $\binom{r}{3} \cdot 3! / 2048^3 = r(r-1)(r-2) / 2048^3$ in the `2^{217}`-scaled `wmix` base (`2^{224} = 128 \cdot 2^{217}`), and at age-$0$/$1$ near endpoints ($d \in \{1, 2, 7, 8\}$) `FirstTerms.exact_mix` ([Uniform2752InteriorBandMixShape](../../src/Uniform2752InteriorBandMixShape.lean), line 31) weights `unchanged v0 xs`, `released xs i` ($2^{6-i}$, paying the oriented prefix $2^{-(i+1)}$ times $2^7 = 128$), and `compulsory xs i` ($2^{5-i}$, paying $2^{-(i+2)} \cdot 128$). **`FirstTerms.first_bound`** ([Uniform2752InteriorBandMixShape](../../src/Uniform2752InteriorBandMixShape.lean), line 64) gives domination at `min c (centers b) = c_idx` over $2^{224}$.
2. **Non-triple branch (`c.1 = false`):** For fixed load $q \in \{4, \dots, 28\}$ and `first_idx = min(2, max(0, s_0(u, q) - j - 1))`, the Row-6 H-table `HTable_q[r][first_idx]` ($0 \le r \le 2q + 4$, 7 age-count bins) is evaluated at the 208 grid endpoints of `Uniform2752InteriorFrozen` (200 intervals $[\mathrm{lo}, \mathrm{hi}]$ plus 8 singletons) and mapped monotonically across each interval:
   - By **`SieveBoundAll.extra0_le` .. `extra20_le`** ([Uniform2752InteriorBandSieveBoundAll](../../src/Uniform2752InteriorBandSieveBoundAll.lean); for the three empty chunk columns $c \in \{8, 15, 16\}$ where `ChOf c = []`, `extraRef q r caps i h c = 0` holds directly by `rfl` / empty sum), **`SieveBinsLookup.bins_eq`** ([Uniform2752InteriorBandSieveBinsLookup](../../src/Uniform2752InteriorBandSieveBinsLookup.lean)), **`Ref.paid_row`** ([Uniform2752InteriorBandBinsPaid](../../src/Uniform2752InteriorBandBinsPaid.lean), line 28), and **`Ref.Prices.paid`** ([Uniform2752InteriorBandMixMass](../../src/Uniform2752InteriorBandMixMass.lean), line 48), at every evaluated grid upper endpoint $r_{\mathrm{hi}}$, `sieveUpper q r_hi first_idx` dominates the $2^{217}$-scaled `Prices.bill` across all 7 bins $j \in \{0, \dots, 6\}$.
   - Because `falling r m` and every `(r - m - k)` factor in `SieveUpperRef.smallLoop` ([Uniform2752InteriorBandSieveUpperRef](../../src/Uniform2752InteriorBandSieveUpperRef.lean), line 36) are monotone nondecreasing in the donor rate $r$, evaluating the ceiling at $r_{\mathrm{hi}}$ dominates every rational rate $r_{\mathrm{rat}} \in [r_{\mathrm{lo}}, r_{\mathrm{hi}}]$ (`FirstTerms.upper` interval lookup).
   - Combining with **`FirstTerms.first_bound`** at $2^{224} = 128 \cdot 2^{217}$ proves `MixFit (2^224)` for all $c_{\mathrm{idx}}, d$.

#### 3.3.3 `EntryFit (2^80)` on all 11 blocks (translated polynomials, no-carry lanes, and 5-line 20-bit affine exclusion proof)

At block $b \in \{0, \dots, 10\}$ (list index $\mathrm{idx} = 10 - b$), flag `fi`, and `(mode, op) ∈ (0, fi.plain) :: fi.locals` where `op = unpack pm`, we must prove `Fits (physRow b fi.f mode c h m) (fees (2^80) h m (op.getD c []))` ([Uniform2752InteriorBandEntryFit](../../src/Uniform2752InteriorBandEntryFit.lean), line 31). By definition of `unpack`, `fees (2^80) h m (op.getD c [])` reads precisely the single lane `idx = (c * pm.tags + tag) * pm.n + h` (with `tag = m.toNat` when `pm.tags = 2`, and `m = pm.marked` when `pm.tags = 1`; zero when `pm.tags = 1 ∧ m ≠ pm.marked`, where no physical transition can change mark status because $0 < \mathrm{lo} < \mathrm{hi}$ fails!). Thus `EntryFit (2^80)` reduces to three exact integer-lane inequalities:

1. **Translated falling-product identity and no-carry ceiling in `core_fast` (`Uniform2754WorkerThreeInteriorCheap.py`, lines 155–227):**
   - Let $p = \max(\mathrm{sites})$ and $a = \mathrm{core.a}$, with $x = p - 32 a$. By `shapes` (lines 125–133), for every nonzero $\mathrm{sites}[d]$, $32 a \le \mathrm{sites}[d] < 4096$, so $0 \le x < 4096 = 2^{12}$ and $0 \le x_d := \mathrm{sites}[d] - 32 a < 4096$.
   - For any entering count $c \le a$ and arrival index $i \in [\mathrm{start}, \mathrm{stop})$,
     $$p - 32(c + i) \;=\; (p - 32 a) + 32(a - c - i) \;=\; x + 32(a - c - i),$$
     so $\prod_{i=\mathrm{start}}^{\mathrm{stop}-1} (p - 32(c + i)) = \sum_{r=0}^{\mathrm{stop}-\mathrm{start}} \mathrm{falling}(1, a - c, \mathrm{start}, \mathrm{stop})[r] \cdot x^r$ identically as polynomials in $x$! And for symmetric unforced extra arrivals (`m ≥ 1, force = -1`), $\mathrm{sites}[d] - 32 c = x_d + 32(a - c)$ splits into the degree-$(r+1)$ term $x_d \cdot x^r$ stored in `acc[day, r]` plus the degree-$r$ term $32(a - c) \cdot x^r$ stored in `acc[-1, r]`, matching `Core.weights` ([Uniform2752InteriorBandCore](../../src/Uniform2752InteriorBandCore.lean), line 33) and `Check_core` (`Uniform2754WorkerThreeInteriorCheapCheck.py`, lines 163–194) identically!
   - Each column `(day, r)` of degree $\delta = r + [d \ge 0] \le 4$ rounds its exact rational coefficient $z_i / \mathrm{R.MASS}$ **upward** to $v_i = \lceil z_i \cdot 2^{80 + 12 \delta} / \mathrm{R.MASS} \rceil$ (`rounded_column`), multiplies by $\mathrm{coeff} \cdot 2^{12(4 - \delta)} < 2^{48}$ so every product sits at uniform scale $2^{80 + 48} = 2^{128}$, sums over all `(day, r)` columns, and applies `shrink(z, 16 * m_len, 48)`.
   - **Zero-carry lane bound:** Across all 792 reachable `core` shapes, $\sum_{(d,r), i} v_i + 16 \cdot m_{\mathrm{len}} < 2^{85}$ (`assert bound < 1 << 85`, line 213). Multiplying by $< 2^{48}$ and adding $2^{48} - 1$ inside `shrink(..., 48)` gives per-lane value $< 2^{85} \cdot 2^{48} = 2^{133} \ll 2^{192}$, so **no lane ever carries into an adjacent 192-bit lane**, and `shrink` returns $\lceil (\sum \text{lane}_i) / 2^{48} \rceil \ge \lceil w_i \cdot 2^{80} / \mathrm{R.MASS} \rceil$ in every lane $i$!
2. **Translated 3-stage Horner bound and no-carry ceiling in `tail_fast` (lines 230–266):**
   - Expanding $(p - 32 c)^m = (x + 32(a - c))^m = \sum_{r=0}^m \binom{m}{r} (32(a - c))^{m-r} x^r$ for $m \le 14$ (`c ≤ a` whenever $m > 0$, because $c > a \Rightarrow c > \lfloor p / 32 \rfloor \Rightarrow p - 32 c = 0$ in `Nat`!) expresses `Matrix.tailParts` ([Uniform2752InteriorBandMatrix](../../src/Uniform2752InteriorBandMatrix.lean), line 127) as $\sum_{r=0}^{14} A_r x^r$.
   - `tail_table` rounds each $A_r / \mathrm{F.MASS}$ **upward** to $T_r = \lceil A_r \cdot 2^{80 + 12 r} / \mathrm{F.MASS} \rceil$ with $\sum_{r, i} T_{r,i} + 3 m_{\mathrm{len}} < 2^{81}$.
   - The three Horner stages (`base = 10, 5, 0`) compute $z_{\mathrm{next}} = \mathrm{shrink}(z \cdot (x^5 \cdot 2^0) + \sum_{i=0}^4 T_{\mathrm{base}+i} \cdot (x^i \cdot 2^{12(5-i)}), m_{\mathrm{len}}, 60)$. Since $x < 2^{12}$, each stage input is $< 2^{81} \cdot 2^{60} = 2^{141} \ll 2^{192}$ (zero inter-lane carry!) and each `shrink(..., 60)` takes an upward ceiling by $2^{60}$, yielding lane value $\ge \lceil (\mathrm{cap} \cdot \mathrm{extra}) \cdot 2^{80} / \mathrm{F.MASS} \rceil$ (note `F.MASS = R.MASS * COST` already incorporates `cap = COST = 2^88` for the rank-free survivor!).
3. **Exact 5-line integer proof of the 20-bit affine `split_fast` slot-exclusion bound (lines 280–336):**
   - At each of the 4 slots $i \in \{0, 1, 2, 3\}$ of the block, let `COST = 2^88`, `H = 2^20`, `U = 32`, and $K := \mathrm{COST} / H = 2^{68} \in \mathbb{N}$. For a non-required, non-free slot $s = (\mathrm{fee}, M)$ with $0 \le \mathrm{fee} \le 2^{88}$ and count $\mathrm{cnt} \in \{c, h\}$:
     - If $M = 0$, $\mathrm{fee} = 0$, `Slot.excluding 32 s cnt = 0`, and `base = slope = limit = 0`.
     - If $M > 0$, `fees(s, 20)` sets $\mathrm{base} = \mathrm{cdiv}(\mathrm{fee} \cdot H, \mathrm{COST}) = \mathrm{cdiv}(\mathrm{fee}, K)$, $\mathrm{slope} = \lfloor (\mathrm{fee} \cdot H \cdot 32) / (\mathrm{COST} \cdot M) \rfloor = \lfloor (32 \cdot \mathrm{fee}) / (K \cdot M) \rfloor$, and $\mathrm{limit} = \min(7, \lfloor M / 32 \rfloor)$, while `count_masks` evaluates $\mathrm{eff} = \min(\mathrm{limit}, \mathrm{cnt}) = \min(7, \lfloor M / 32 \rfloor, \mathrm{cnt})$ in parallel bit-planes and subtracts $\mathrm{eff} \cdot \mathrm{slope}$ from $\mathrm{base}$.
     - **Lemma 3.2 (Exact affine exclusion domination).** *For all $0 \le \mathrm{fee} \le 2^{88}$, $M > 0$, and $\mathrm{cnt} \in \mathbb{N}$,*
       $$0 \;\le\; \mathrm{cdiv}\bigl(\mathrm{Slot.excluding}\;32\;(\mathrm{fee}, M)\;\mathrm{cnt} \cdot 2^{20},\; 2^{88}\bigr) \;\le\; \mathrm{base} - \mathrm{eff} \cdot \mathrm{slope} \;\le\; 2^{20},$$
       *and consequently $\dfrac{\mathrm{Slot.excluding}\;32\;(\mathrm{fee}, M)\;\mathrm{cnt}}{2^{88}} \le \dfrac{\mathrm{base} - \mathrm{eff} \cdot \mathrm{slope}}{2^{20}}$.*
     - *Proof of Lemma 3.2 (5 lines of `Nat` arithmetic).*
       (a) By `Nat.div_mul_le_self`, $\mathrm{slope} \cdot (K \cdot M) \le 32 \cdot \mathrm{fee}$, and by definition of `cdiv`, $\mathrm{fee} \le \mathrm{base} \cdot K$.
       (b) Since $32 \cdot \mathrm{eff} \le M$, $\mathrm{eff} \cdot \mathrm{slope} \cdot K \cdot M \le \mathrm{eff} \cdot 32 \cdot \mathrm{fee} \le M \cdot \mathrm{fee} \le M \cdot (\mathrm{base} \cdot K)$; cancelling $K \cdot M > 0$ gives $\mathrm{eff} \cdot \mathrm{slope} \le \mathrm{base}$ (and $\mathrm{base} \le \mathrm{cdiv}(2^{88}, 2^{68}) = 2^{20}$).
       (c) Put $R := (\mathrm{base} - \mathrm{eff} \cdot \mathrm{slope}) \cdot K \ge 0$. Since $\mathrm{eff} \le \mathrm{cnt}$ and $32 \cdot \mathrm{eff} \le M$, in `Nat` subtraction $\mathrm{fee} \cdot (M - 32 \cdot \mathrm{cnt}) \le \mathrm{fee} \cdot (M - 32 \cdot \mathrm{eff}) = \mathrm{fee} \cdot M - 32 \cdot \mathrm{fee} \cdot \mathrm{eff}$.
       (d) Meanwhile $R \cdot M = \mathrm{base} \cdot K \cdot M - \mathrm{eff} \cdot (\mathrm{slope} \cdot K \cdot M) \ge \mathrm{fee} \cdot M - 32 \cdot \mathrm{fee} \cdot \mathrm{eff} \ge \mathrm{fee} \cdot (M - 32 \cdot \mathrm{cnt})$.
       (e) Since $M > 0$, $\mathrm{fee} \cdot (M - 32 \cdot \mathrm{cnt}) \le R \cdot M \iff \mathrm{Slot.excluding}\;32\;(\mathrm{fee}, M)\;\mathrm{cnt} = \mathrm{cdiv}(\mathrm{fee} \cdot (M - 32 \cdot \mathrm{cnt}), M) \le R = (\mathrm{base} - \mathrm{eff} \cdot \mathrm{slope}) \cdot K \iff \mathrm{cdiv}(\mathrm{excluding} \cdot 2^{20}, 2^{88}) \le \mathrm{base} - \mathrm{eff} \cdot \mathrm{slope}$. $\square$
   - **No underflow / no carry across the 4-slot bit-fold in `split_fast`:** At each step $i = 3, 2, 1, 0$, every lane of `high` is $\ge 0$ and is multiplied by $\mathrm{base} - \mathrm{eff} \cdot \mathrm{slope} \in [0, 2^{20}]$ (because `(high & mask) << bit` reconstructs `eff * high_lane` lane-by-lane with zero cross-lane interference, and `high * base - slope * (eff * high) = (base - eff * slope) * high ≥ 0` in every lane!). After 4 steps ($4 \times 20 = 80$ bits), every lane is $< 2^{85} \cdot (2 \cdot 2^{20})^4 = 2^{169} \ll 2^{192}$ (zero carry!). When `¬ last`, `quiet` is the exact `req`-mask slice of `raw`, so `z` contains `quiet << 80` as one of its nonnegative summands (`z ≥ quiet << 80` in every lane), and `shrink(z - (quiet << 80), m, 80)` rounds `(total - clean) / 2^80` **upward**, matching `Matrix.splitWith` ([Uniform2752InteriorBandMatrix](../../src/Uniform2752InteriorBandMatrix.lean), line 97) and proving `EntryFit (2^80)`!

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

3. **Discharging `checks : prog.Checked (unpackedInputs k q c prev) BandState ...`:**
   - Apply **`PhysicalProgram.physical_program`** ([Uniform2752InteriorBandPhysicalProgram](../../src/Uniform2752InteriorBandPhysicalProgram.lean), line 11) with `Ends` (§3.3.1), `hq : q ≤ 28`, `EntryFit (2^80)` (§3.3.3), `MixFit (2^224)` (§3.3.2), and `a := addr`.
   - At each $L < 11$ and $s : \mathrm{BandState}$ with $c_L := s.\mathrm{count.val}$:
     - If $s.\mathrm{layer.val} \ne L$ or $c_L > \mathrm{before}\;L$ or $(s.\mathrm{change.val}, s.\mathrm{flag.val}, s.\mathrm{exceeded})$ is not an active state tuple at layer $L$, `prog.w L s = 0`, so **`PhysicalDate.inactive`** applies immediately.
     - If $L \ne j / 4$ and $s$ is active, define the scale-normalized step weight $w_{L,s}(x) := \mathcal{W}_L^{\mathrm{raw}}(s \to x) / \mathrm{Boundary.scale}\;L\;c_L$ (note $\mathrm{Boundary.scale}\;L\;c_L = 16^{c_L - \mathrm{Boundary.centers}\;L} \ge 1 > 0$). Then `up : ∀ x, prog.w L s x ≤ Boundary.scale L c_L * w_{L,s} x` holds with **exact equality**, and **`PhysicalDate.ordinary`** ([Uniform2752InteriorBandPhysicalDate](../../src/Uniform2752InteriorBandPhysicalDate.lean), line 20) applies with `PhysicalStep` (`side x := decide (x.flag.val % 2 = 1)` — satisfying `(2 * fi.f + (side x).toNat) % 8 = x.flag.val` for `link` in [Uniform2752InteriorBandPhysicalStep](../../src/Uniform2752InteriorBandPhysicalStep.lean), line 26) and `cost` verified explicitly in Step E(5) below.
     - If $L = j / 4$ and $s$ is active (so `s.change = 0` and $c_L \le \mathrm{before}(j / 4) \le 28$), factor $\mathcal{W}_L^{\mathrm{raw}}(s \to x) = \sum_{d \in \mathrm{alternatives}} \mathrm{rate}_s(d.1) \cdot \mathcal{W}_{L, d.1}^{\mathrm{raw}}(s \to x)$, set $w_{L,s,d}(x) := \mathcal{W}_{L, d.1}^{\mathrm{raw}}(s \to x) / \mathrm{Boundary.scale}\;L\;c_L$, and apply **`PhysicalDate.first`** (line 30): `up` holds with exact equality, `cap : rate_s d ≤ H_phys fi.f (index L c_L) d` holds by §3.3.2, and `steps` supplies one `PhysicalStep` per `ChangeSource`.
   - `terminal`, `legal`, `mass`, and `entry` hold directly from the definitions of `prog.guard` and `prog.init` (since for each $c_0 \le 28$, at most the unique state `⟨0, 0, 0, ⟨c_0, _⟩, false⟩` has `prog.init s ≠ 0` when $c_0 \le q$, and for $q < c_0 \le 28$, `binomial u q c_0 = Nat.choose q c_0 * ... = 0`).

4. **Complete transcription-grade proof of whole-fiber `pay` (`DrawPaid P affineKernel` → `paidSound P`):**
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
          (ii) the center sets, entering counts `x.blockCenters`, exit counts `x.blockExits`, extra-arrival tuples `x.extraArr`, `x.compulsoryArr`, and oriented near-case target turns `ob w j 0..z+1` ($j + z + 2 \le 34 < 44$) all match $(\gamma_{\mathrm{tgt}}, \gamma)$, and $C_{44}(\gamma_{\mathrm{tgt}}, \gamma) := \{ \ell \in \mathrm{Fin}\;q \mid p_\ell(44) = w_{44} \}$ has $|C_{44}| = c_{11} \le 12$;
          (iii) `x.siteWitness` assigns `some ℓ_σ` precisely to the active site slots $\sigma \in \mathrm{Act}(x)$ of `x.largeArcs`, `x.smallSeq`, and `x.ordChoice` (`none` off $\mathrm{Act}(x)$), with **pairwise distinct** labels $\ell_\sigma \ne \ell_{\sigma'}$ whenever $\sigma \ne \sigma'$ lie at the same date (and disjoint from the extra-arrival labels at that date and from $C_s$ within the 10-turn ordinary / 12-turn survivor exclusion windows of §2.4(2)): for every $\sigma \in \mathrm{Act}(x)$ of date $s(\sigma) \le 44$, $p_{\ell_\sigma}(s(\sigma)) = \mathrm{siteOf}(w, \sigma)$; and for every $\sigma \in \mathrm{Act}_{45}(x)$ (date-45 $X$-markers in `lateTree m` for $36 \le t \le 43$; note first-cone dates satisfy $j + 1 + 8 \le 36 \le 44$), $p_{\ell_\sigma}(44) = \mathrm{parent44}(w, \sigma)$ (the unique date-44 parent of $\mathrm{siteOf}(w, \sigma)$ on the outer branch);
          (iv) writing `x.guardPerm = ⟨h, π⟩`, for every $r < h$, $\pi(r) \notin C_{44}(\gamma_{\mathrm{tgt}}, \gamma)$ and $(p_{\pi(r)}(44) - w_{44}) \bmod 2049 \in J := \{512, 513, 1024, 1025, 1536, 1537\}$.
        - `VecPred x γ_tgt γ V_tgt V` (for fixed $(\gamma_{\mathrm{tgt}}, \gamma)$, reads **only** $(V_{\mathrm{tgt}}, V) \in \mathrm{Vector11} \times (\mathrm{Fin}\;q \to \mathrm{Vector11})$):
          $$\mathrm{VecPred}\;x\;\gamma_{\mathrm{tgt}}\;\gamma\;V_{\mathrm{tgt}}\;V \;:=\; \forall b \in \mathrm{Fin}\;11,\; \mathrm{blockUnresMask}_b(\gamma_{\mathrm{tgt}}, \gamma, V_{\mathrm{tgt}, b}, (V_{\ell, b})_\ell) = x.\mathrm{unresMask}\;b,$$
          with `(x.unresMask ⟨j / 4, _⟩).val.testBit (j % 4) = true`.
        - `ColPred x γ_tgt γ κ_tgt κ` (for fixed $(\gamma_{\mathrm{tgt}}, \gamma)$, reads **only** $(\kappa_{\mathrm{tgt}}, \kappa) \in \mathrm{Column} \times (\mathrm{Fin}\;q \to \mathrm{Column})$):
          $$\mathrm{ColPred}\;x\;\gamma_{\mathrm{tgt}}\;\gamma\;\kappa_{\mathrm{tgt}}\;\kappa \;:=\; \Bigl(\forall \sigma \in \mathrm{Act}_{45}(x),\;\kappa_{\ell_\sigma}.1 = \mathrm{reqBit44}(w, \sigma)\Bigr) \;\wedge\; \mathrm{MinGuardPerm}\;\gamma_{\mathrm{tgt}}\;\gamma\;x.\mathrm{guardPerm}\;\kappa_{\mathrm{tgt}}\;\kappa,$$
          where `MinGuardPerm` states that `Masks.Guard` holds at date 44 and `x.guardPerm` is a permutation of $H_{\min}(a, r)$.
     3. *Proof of the pointwise implication (`interiorD ∧ Helpers.A ∧ Realized x → CorePred ∧ VecPred ∧ ColPred`) and conditional independence:*
        - Every clause of `CorePred` holds on `interiorD ∧ Helpers.A ∧ Realized x`: in particular, same-date site distinctness in §2.4(2) forces $p_{\ell_\sigma}(s) \ne p_{\ell_{\sigma'}}(s)$, so $\ell_\sigma \ne \ell_{\sigma'}$; for $\sigma \in \mathrm{Act}_{45}(x)$, `step (p_{ℓ_σ} 44) (Event.turn ℓ_σ 44) = siteOf(w, σ)` decomposes uniquely into $p_{\ell_\sigma}(44) = \mathrm{parent44}(w, \sigma)$ (`CorePred`) and $\kappa_{\ell_\sigma}.1 = \mathrm{reqBit44}(w, \sigma)$ (`ColPred`) because `Near.sep45` ([Uniform2752InteriorFoldGuardSep](../../src/Uniform2752InteriorFoldGuardSep.lean), line 185) excludes the target/sibling parents so the active outer parent at date 44 is unique; and every $\pi(r) \in H_{\min}$ has non-zero guard mask by minimality (§2.4(1)), so `GuardMask.mask_eq_zero_iff` (`Affects`) forces $(p_{\pi(r)}(44) - w_{44}) \bmod 2049 \in J$.
        - On `interiorD ∧ Realized x`, `deepAt j` gives `¬ Direct ... j`, so **`Cover.unres_at_first`** ([Uniform2752InteriorFoldCover](../../src/Uniform2752InteriorFoldCover.lean)) forces bit $j \bmod 4$ of `x.unresMask (j / 4)` to be `true`, giving `VecPred`; and `Event.regular` gives `Masks.Guard`, giving `ColPred`.
        - Finally, for fixed $(\gamma_{\mathrm{tgt}}, \gamma)$ satisfying `CorePred x γ_tgt γ`, **conditional independence** holds at two levels:
          (a) By **`Law.avg_prod`**, $(V_{\mathrm{tgt}}, V)$ and $(\kappa_{\mathrm{tgt}}, \kappa)$ are independent uniform draws on product spaces, so for every $x \in F(\tau)$ and fixed $(\gamma_{\mathrm{tgt}}, \gamma)$,
          $$\mathrm{avg}_{V, \kappa}\bigl(\mathbf{1}[\mathrm{VecPred}\;x] \cdot \mathbf{1}[\mathrm{ColPred}\;x]\bigr) \;=\; \Bigl(\mathrm{avg}_{V_{\mathrm{tgt}}, V}\;\mathbf{1}[\mathrm{VecPred}\;x]\Bigr) \cdot \Bigl(\mathrm{avg}_{\kappa_{\mathrm{tgt}}, \kappa}\;\mathbf{1}[\mathrm{ColPred}\;x]\Bigr).$$
          (b) Inside `ColPred`, define $L_{45}(x) := \{ \ell_\sigma \mid \sigma \in \mathrm{Act}_{45}(x) \}$ and $L_{\mathrm{aff}}(\gamma_{\mathrm{tgt}}, \gamma) := \{ \ell \in \mathrm{Fin}\;q \mid (p_\ell(44) - w_{44}) \bmod 2049 \in J \cup \{0\} \}$. By **`Near.sep45`**, for every $\sigma \in \mathrm{Act}_{45}(x)$, $(\mathrm{parent44}(w, \sigma) - w_{44}) \bmod 2049 \notin \mathrm{Forbidden} \supseteq J \cup \{0\}$, so **$L_{45}(x) \cap L_{\mathrm{aff}}(\gamma_{\mathrm{tgt}}, \gamma) = \emptyset$**! Moreover, for every $\ell \notin L_{\mathrm{aff}}(\gamma_{\mathrm{tgt}}, \gamma)$ and **every** $\kappa_\ell \in \mathrm{Column}$, `GuardMask.mask (realize (p_ℓ 44) κ_ℓ) (realize w_44 κ_tgt) = 0` by `GuardMask.mask_eq_zero_iff` (`¬ Affects` outside offsets $J \cup \{0\}$). Therefore `MinGuardPerm` reads **only** $(\kappa_{\mathrm{tgt}}, (\kappa_\ell)_{\ell \in L_{\mathrm{aff}}})$, while $\forall \sigma \in \mathrm{Act}_{45}(x),\;\kappa_{\ell_\sigma}.1 = \mathrm{reqBit44}(w, \sigma)$ reads **only** the pairwise distinct coordinates $(\kappa_{\ell_\sigma})_{\sigma \in \mathrm{Act}_{45}(x)}$ in $L_{45}(x)$! Since $\mathrm{Column} = \mathrm{Bool} \times \mathrm{Bool} \times \mathrm{Fin}\;255$ (`card = 1020`, uniform first bit of probability $510 / 1020 = 1/2$), partitioning $\mathrm{Fin}\;q$ into $L_{45}(x)$, $L_{\mathrm{aff}}$, and the complement gives exact factorization:
          $$\mathrm{avg}_{\kappa_{\mathrm{tgt}}, \kappa}\;\mathbf{1}[\mathrm{ColPred}\;x] \;=\; \Bigl(\frac{1}{2}\Bigr)^{|\mathrm{Act}_{45}(x)|} \cdot \mathrm{avg}_{\kappa_{\mathrm{tgt}}, \kappa}\;\mathbf{1}\bigl[\mathrm{MinGuardPerm}\;\gamma_{\mathrm{tgt}}\;\gamma\;x.\mathrm{guardPerm}\;\kappa_{\mathrm{tgt}}\;\kappa\bigr].$$

   - **Step C (Relaxation to all injective tuples matching `N_strict` via offset-tuple decomposition, moving `(g / 2048)^h` to Step E):**
     Fix $(\gamma_{\mathrm{tgt}}, \gamma)$ with $|C_{44}(\gamma_{\mathrm{tgt}}, \gamma)| = c_{11} \le 12$. For each $h \in \{0, \dots, 4\}$ and each **specific offset tuple** $\Delta = (\Delta_0, \dots, \Delta_{h-1}) \in J^h$ ($|J| = 6$), define $N_{\mathrm{strict}}(c_{11}, h; \Delta) \in \mathbb{N}$ to be the number of column tuples $(\kappa_{\mathrm{tgt}}, (\kappa_{\mathrm{ctr}, i})_{i < c_{11}}, (\kappa_{\mathrm{wit}, r})_{r < h}) \in \mathrm{Column} \times \mathrm{Column}^{c_{11}} \times \mathrm{Column}^h$ (out of $1020^{1 + c_{11} + h}$) such that, setting $U_0 := \mathrm{orTuple}_i\;\mathrm{mask}(\mathrm{realize}\;0\;\kappa_{\mathrm{ctr}, i},\;\mathrm{realize}\;0\;\kappa_{\mathrm{tgt}})$ and $U_{r+1} := U_r \mathbin{|||} m_r$ with $m_r := \mathrm{mask}(\mathrm{realize}\;\Delta_r\;\kappa_{\mathrm{wit}, r},\;\mathrm{realize}\;0\;\kappa_{\mathrm{tgt}})$, every $r < h$ satisfies $U_r \ne 15 \wedge (m_r \mathbin{\&} \sim U_r) \ne 0$ and $U_h = 15$.
     1. *Exact identity $\sum_{\Delta \in J^h} N_{\mathrm{strict}}(c_{11}, h; \Delta) = N_{\mathrm{strict}}(c_{11}, h)$:* In `guard_counts(false)` (`Uniform2754WorkerThreeInteriorCheap.py`, lines 57–85), `other = hist(outside)` sums the mask histograms of `words.columns(Δ_r, ranks)` across all $6$ offsets $\Delta_r \in J$ at each of the $h$ steps (`sum(other.values()) = 6 * 1020 = 6120`). Expanding that 6-offset sum over $r = 0, \dots, h - 1$ by distributivity yields $\sum_{\Delta \in J^h} N_{\mathrm{strict}}(c_{11}, h; \Delta) = N_{\mathrm{strict}}(c_{11}, h)$.
     2. *Pointwise relaxation from $H_{\min}$ to all injective tuples:* In $F(\tau)$, `x.guardPerm = ⟨h, π⟩` ranges over all $h \in \{0, \dots, 4\}$ and all injective $\pi : \mathrm{Fin}\;h \hookrightarrow \mathrm{Fin}\;q$, weighted by $1 / h!$ (independent of `x.guardPerm` elsewhere in `descMass`). For fixed $(\gamma_{\mathrm{tgt}}, \gamma, \kappa_{\mathrm{tgt}}, \kappa)$, **at most one** subset $H_{\min}$ satisfies `MinGuardPerm`; and when `MinGuardPerm` holds for $\langle h, \pi\rangle$, §2.4(1) implies both $\forall r < h,\;\pi(r) \notin C_{44}$ and strict OR-growth $\mathrm{StrictGrow}(C_{44}, \pi; \kappa_{\mathrm{tgt}}, \kappa)$ (with $U_r \ne 15$ for $r < h$ by minimality of $|H_{\min}| = h$, and $U_h = 15$), while $(p_{\pi(r)}(44) - w_{44}) \bmod 2049$ equals a **unique** $\Delta_r \in J$. Dropping the requirement $\mathrm{Im}(\pi) = H_{\min}$ therefore gives the pointwise upper bound on every $(\kappa_{\mathrm{tgt}}, \kappa)$:
        $$\sum_{h=0}^{4} \frac{1}{h!} \sum_{\pi : \mathrm{Fin}\;h \hookrightarrow \mathrm{Fin}\;q} \mathbf{1}\bigl[\mathrm{MinGuardPerm}\;\gamma_{\mathrm{tgt}}\;\gamma\;\langle h, \pi\rangle\;\kappa_{\mathrm{tgt}}\;\kappa\bigr] \;\le\; \sum_{h=0}^{4} \sum_{\Delta \in J^h} \frac{1}{h!} \sum_{\pi : \mathrm{Fin}\;h \hookrightarrow (\mathrm{Fin}\;q) \setminus C_{44}} \Bigl(\prod_{r=0}^{h-1} \mathbf{1}\bigl[p_{\pi(r)}(44) = w_{44} + \Delta_r\bigr]\Bigr) \cdot \mathbf{1}\bigl[\mathrm{StrictGrow}(C_{44}, \pi; \kappa_{\mathrm{tgt}}, \kappa)\bigr]$$
        (addition in `Fin 2049` modulo $2049$).
     3. *Exact `Column` average per $(h, \Delta, \pi)$:* Fix $h$, $\Delta \in J^h$, and injective $\pi : \mathrm{Fin}\;h \hookrightarrow (\mathrm{Fin}\;q) \setminus C_{44}$ satisfying $\forall r < h,\;p_{\pi(r)}(44) = w_{44} + \Delta_r$. Because $C_{44}$ ($c_{11}$ distinct indices) and $\pi(0), \dots, \pi(h-1)$ ($h$ pairwise distinct indices outside $C_{44}$) form $c_{11} + h$ **pairwise distinct** coordinates of `Fin q`, **`Law.avg_fst`** integrates out the remaining $q - c_{11} - h$ helper columns, and translation invariance of `Masks.supplies` under $+ w_{44} \pmod{2049}$ identifies the uniform average of $\mathbf{1}[\mathrm{StrictGrow}(C_{44}, \pi; \kappa_{\mathrm{tgt}}, \kappa)]$ over $\mathrm{Column} \times \mathrm{Column}^{c_{11} + h}$ with
        $$\frac{N_{\mathrm{strict}}(c_{11}, h; \Delta)}{1020^{1 + c_{11} + h}},$$
        which is **independent of $(\gamma_{\mathrm{tgt}}, \gamma, \pi)$**!
     4. *Moving $(g_{f_{11}} / 2048)^h$ cleanly to Step E:* Pulling $\sum_{h=0}^4 \sum_{\Delta \in J^h} \frac{N_{\mathrm{strict}}(c_{11}, h; \Delta)}{1020^{1 + c_{11} + h} \cdot h!}$ outside the `Core k` expectation leaves, inside the `Core k` expectation for each fixed $(h, \Delta)$, the sum over injective tuples $\pi : \mathrm{Fin}\;h \hookrightarrow (\mathrm{Fin}\;q) \setminus C_{44}$ of $\prod_{r=0}^{h-1} \mathbf{1}[p_{\pi(r)}(44) = w_{44} + \Delta_r]$ — i.e., $h$ distinct non-root terminal contacts $Y_{\mathrm{guard}}(h, \Delta) = \{\mathrm{gslot}_0, \dots, \mathrm{gslot}_{h-1}\}$, where $\mathrm{gslot}_r$ requests the **single fixed date-44 site** $w_{44} + \Delta_r \in \mathrm{Fin}\;2049$! Note that in `Rates.finish` ([Uniform2752InteriorBandRates](../../src/Uniform2752InteriorBandRates.lean), line 148), `prices.guard = [3, 7].map (fun f => cdiv (site K I sel 44 11 f true) 32)` computes the **single-site** unscaled guard price $g_{f_{11}}$ ($f' = 3$ for $f_{11} = 0$, $f' = 7$ for $f_{11} = 4$, since lags $9..11$ at date $44$ lie in block $8$ = bit $2$ of $f_{11}$ while bits $0, 1$ are conservatively set to $1$). Once Step E bounds the `Core k` expectation for each fixed $(h, \Delta)$ by the $(h, \Delta)$-independent 11-block factor times $\prod_{r=0}^{h-1} (\mathrm{bill.Q}\;\mathrm{gslot}_r / 2048) \le (g_{f_{11}} / 2048)^h$, summing over $(h, \Delta)$ and multiplying by $2^{200}$ recovers
        $$\sum_{h=0}^{4} \Bigl(\sum_{\Delta \in J^h} N_{\mathrm{strict}}(c_{11}, h; \Delta)\Bigr) \frac{g_{f_{11}}^h \cdot 2^{200}}{1020^{1 + c_{11} + h} \cdot h! \cdot 2048^h} \;=\; \sum_{h=0}^{4} \frac{N_{\mathrm{strict}}(c_{11}, h) \cdot g_{f_{11}}^h}{1020^{1 + c_{11} + h} \cdot h! \cdot 2048^h} \cdot 2^{200} \;=\; \mathrm{prog.guard}\;s_{11}.$$

   - **Step D (Exact conditional `Vector11` expectation $\to$ 11 independent block word laws):**
     Fix $(\gamma_{\mathrm{tgt}}, \gamma)$ with block-$b$ entering center count $c_b$, block-$b$ exiting center count $d_{\mathrm{exit}, b}$ (so $c_{b+1} = c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b - d_{\mathrm{exit}, b}$), compulsory arrival bit $\mathrm{forced}_b \in \{0, 1\}$, and $m_{\mathrm{blk}, b} = \sum_{s=4b}^{4b+3} m_s$ extra arrivals in block $b$. Since `Vector11` is a product $\prod_{b=0}^{10} \mathrm{BlockWord}_b$ across the 11 blocks, **`Law.avg_prod`** factors $\mathrm{avg}_{V_{\mathrm{tgt}}, V}\;\mathbf{1}[\mathrm{VecPred}\;x]$ into $\prod_{b=0}^{10} W_b(\gamma_{\mathrm{tgt}}, \gamma, M_b)$, where $M_b = (x.\mathrm{unresMask}\;b).\mathrm{val}$:
     1. When $c_b < k_{\mathrm{book}(b)}$ and $m_{\mathrm{blk}, b} < 5$ (`K.small = 5`): on fixed arrival days $(d_1, \dots, d_{m_{\mathrm{blk}, b}}) \in \{0, 1, 2, 3\}^{m_{\mathrm{blk}, b}}$ and center divergence profiles, Möbius inversion **`Core.pack`** ([Uniform2752InteriorBandCore](../../src/Uniform2752InteriorBandCore.lean), line 64) over the 16 subsets of `Fin 4` expresses $W_b(\gamma_{\mathrm{tgt}}, \gamma, M_b)$ as $t_{M_b} / (M.n \cdot (16 M.n)^{c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b})$, bounded upward by the ceiling field `z_{M_b} / M.law` stored in **`Core.masks`** (line 106, after factoring out $1 / ((2 \cdot K.b)^{m_{\mathrm{blk}, b}} \cdot m_{\mathrm{blk}, b}!)$ for the extra arrivals).
     2. When $c_b \ge k_{\mathrm{book}(b)}$ or $m_{\mathrm{blk}, b} \ge 5$ (the tail regime): bound $W_b(\gamma_{\mathrm{tgt}}, \gamma, M_b) \le 1$ (valid in the proved upper direction, setting `cap = K.cost` on every mask!), leaving the pure turn-bit survival polynomial $(15 x_{\mathrm{sup}} + z_{\mathrm{sup}})$ of **`Core.tail`** (line 229).

   - **Step E (`Core k` expectation: explicit matching construction, `orders.valid`, `Encoded.grid_sweep`, and exact equality to `pathW`):**
     Now fix $(h, \Delta) \in \bigcup_{h=0}^4 (\{h\} \times J^h)$, fix a mask tuple $(M_0, \dots, M_{10})$ compatible with $(f_0, \dots, f_{11})$ (meaning $\mathrm{sideBit}(M_b, b) = f_{b+1} \bmod 2$ for $0 \le b < 11$, and $M_{b_{\mathrm{first}}}.\mathrm{testBit}(j \bmod 4) = \mathrm{true}$), fix block arrival counts $(m_{\mathrm{blk}, 0}, \dots, m_{\mathrm{blk}, 10})$ and exit counts $(d_{\mathrm{exit}, 0}, \dots, d_{\mathrm{exit}, 10})$ compatible with $c_{b+1} = c_b + m_{\mathrm{blk}, b} + \mathrm{forced}_b(d_\tau) - d_{\mathrm{exit}, b}$ and $m_{\mathrm{exc}, b+1}$, and take $u^q$ times the `Core k` expectation (absorbing the $(1/2)^{|\mathrm{Act}_{45}(x)|}$ factor from Step B(3b) into each date-45 site's hit probability):
     1. *Initial center set $C_0$:* Sum over the $\binom{q}{c_0}$ subsets $C_0 \subseteq \mathrm{Fin}\;q$ of size $c_0$. Conditioning on $\gamma_\ell.\mathrm{start} = w_0$ for $\ell \in C_0$ (probability $u^{-c_0}$) and $\gamma_\ell.\mathrm{start} \ne w_0$ for $\ell \notin C_0$ (probability $((u - 1)/u)^{q - c_0}$), multiplied by $u^q$, gives exact factor
        $$\binom{q}{c_0} (u - 1)^{q - c_0} \;=\; \mathrm{Boundary.binomial}\;u\;q\;c_0 \;=\; \mathrm{prog.init}\;s_0,$$
        leaving $(\gamma_\ell)_{\ell \notin C_0}$ independent with $\gamma_\ell.\mathrm{start}$ uniform on the $u - 1$ non-target starting sites and $(\gamma_\ell)_{\ell \in C_0}$ starting at $w_0$ with independent uniform 44-turn bitstrings!
     2. *Near-case target-turn prefix at $b_{\mathrm{first}} = j / 4$:* Conditioning on $\gamma_{\mathrm{tgt}}$, if $d_\tau \in \{1, \dots, 6\}$ (`freeSlot` at offset $i = d_\tau - 1$), the target's oriented turn bits after $j$ satisfy the prefix $(0^i, 1)$ of probability $2^{-(i+1)}$; if $d_\tau \in \{7, \dots, 12\}$ (`compulsoryArr` at offset $i = d_\tau - 7$), they satisfy $0^{i+2}$ of probability $2^{-(i+2)}$; if $d_\tau = 0$, probability $\le 1$. These exact factors $1, 2^{-(i+1)}, 2^{-(i+2)}$ match `unchanged`, `released`, and `compulsory` in **`FirstTerms.exact_mix`** ([Uniform2752InteriorBandMixShape](../../src/Uniform2752InteriorBandMixShape.lean), line 31) divided by $128$.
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
            - **Case 2 ($y$ is an unmatched nonhead, $\forall t \in I_{\mathrm{roots}},\;(c_{\mathrm{conf}}\;t).2\;y = \mathrm{none}$):** Then `c i = bill.b y / 2048 = (max (bill.basic y - bill.deduct y) 0 + bill.exits y) / 2048`. Apply **`StepBound` Branch 3 (`Or.inr (Or.inr Scaled)`)** with $B = 2048 > 0$, $L = \mathrm{bill.basic}\;y$ (note `q ≤ L` whenever $y$ is reachable, by `Rates.basic`: `if b.1 = 0` then `w i pref ≡ 0` directly, else $L \ge q$!), $A = \mathrm{bill.exits}\;y$, `base ℓ` = non-exit hit probability of $\ell$ at $y$ ($\le L / q$ per helper $\ell \notin C_0$, and $0$ on $\ell \in E_i(\mathrm{pref})$), and `extra ℓ` = center-exit hit probability of $\ell$ at $y$ ($\sum_\ell \mathrm{extra}\;\ell \le \mathrm{bill.exits}\;y = A$). It suffices to exhibit $E_i(\mathrm{pref}) \subseteq \mathrm{Fin}\;q$ on which `base ℓ = 0` with `(bill.deduct y : ℚ) ≤ E_i(pref).card` (`d := Nat.ceil (bill.deduct y)` or integer `deduct`!):
              1. *Ordinary root site $y \in L.\mathrm{model.sitesOf}\;t$ ($t \in A_{\mathrm{slots}} \cup D_{\mathrm{slots}}$) at date $s(y)$ in block $b = t / 4$:* Every ordinary marker/direct/outer site satisfies `BandOrder.Ordinary tape target (s y) (siteOf w y)` (`BandCover2752` §3). Let $C_{\mathrm{ref}}$ be the block-$b$ entering center set $C_{4b}$ (of size $c_b$) when $t < j$, or the post-block-$b$ surviving/updated center set $C_{4(b+1)}$ (of size $c_{b+1} = h_b$, at turn $a_{\mathrm{ref}} = 4b$ or $4b + 4$ within $10$ turns of $s(y) \in [t, t+9]$!). By **`BandOrder.Ordinary.excludes`** ([Uniform2752InteriorBandExclusion](../../src/Uniform2752InteriorBandExclusion.lean), line 27), no helper $\ell \in C_{\mathrm{ref}}$ can occupy `siteOf w y` at date $s(y)$ without having exited in an earlier block (already excluded from `base`!). Thus $E_i := C_{\mathrm{ref}}$ gives $|E_i| = c_b$ (for $t < j$) or $c_{b+1}$ (for $t > j$), matching `bill.deduct y` and yielding `Model.Discount` with $H'(t) = \mathrm{Slot.excluding}\;32\;\mathrm{slots}[t]\;\mathrm{cnt}_t / 2^{88}$.
              2. *First-cone site $y \in m_j$ ($t = g.\mathrm{first} = j$, block $b_{\mathrm{first}} = j / 4$, start $a_0 = 4 b_{\mathrm{first}}$, date $s(y) \in [j + 1, j + 9] \subseteq [a_0, a_0 + 12]$):* Let `earlier` be the set of prefix labels $\{\mathrm{pref}\;i' \mid y_{i'} \in m_j,\;i' < i\}$. Because `site` enumerates $m_j$ in increasing `a.rank` order (`Encoded.number`), `earlier.card = a.rank y`, and all labels in `earlier` are pairwise distinct (`oneMark`!) and cannot hit $y$ at $s(y)$ (`fresh`, since $y$ is an **unmatched nonhead** and same-date first markers are disjoint while lag $< 10$ prevents re-hitting within $m_j$!). Applying **`BandOrder.first_exclusion`** ([Uniform2752InteriorBandExclusion](../../src/Uniform2752InteriorBandExclusion.lean), line 64) with $C = C_{4 b_{\mathrm{first}}}$ ($|C| = c_{b_{\mathrm{first}}}$) and $|{\mathrm{exits}}| = d_{\mathrm{exit}, b_{\mathrm{first}}} \le e_{\mathrm{cap}}$ sets $E_i := \mathrm{firstExcluded}\;a_0\;s(y)\;C\;\mathrm{exits}\;\mathrm{earlier}$ and proves both $\forall \ell \in E_i,\;\mathrm{base}\;\ell = 0$ and
                 $$|E_i| \;\ge\; \bigl(\text{if } s(y) \le 4 b_{\mathrm{first}} + 10 \text{ then } c_{b_{\mathrm{first}}} \text{ else } c_{b_{\mathrm{first}}} - e_{\mathrm{cap}}\bigr) + a.\mathrm{rank}\;y \;=\; \mathrm{bill.deduct}\;y,$$
                 simultaneously discharging `orders.valid` at $y$ and the `deduct` premise of **`Encoded.grid_sweep`**!
              3. *Extra-arrival site $y \in Y_{\mathrm{arr}}$ (the $r$-th extra arrival of block $b$, $0 \le r < m_{\mathrm{blk}, b}$, at date $s(y) \in [4b, 4b+3]$):* Here $A_s = \mathrm{otherPar}(w_s, w.\mathrm{dir}\;s)$ satisfies `BandOrder.Ordinary`, so **`BandOrder.Ordinary.excludes`** excludes all $c_b$ entering centers $C_{4b}$, and distinctness of block-$b$ extra arrivals excludes the $r$ earlier block-$b$ arrivals $\{\mathrm{pref}\;i'\}$ ($r$ labels disjoint from $C_{4b}$ because none of them was centered at $4b$!). Thus $E_i := C_{4b} \cup \mathrm{earlierArr}_b$ has $|E_i| = c_b + r$ (giving numerator $(p_b - 32(c_b + r))$ over $2 \cdot 2048 \cdot m_{\mathrm{blk}, b}!$ via **`Arrival.law_bound`** for unforced blocks and **`Arrival.compulsory`** for compulsory blocks in [Uniform2752InteriorBandArrivalLaw](../../src/Uniform2752InteriorBandArrivalLaw.lean), lines 25 and 40).
              4. *Single-offset terminal guard site $y = \mathrm{gslot}_r \in Y_{\mathrm{guard}}(h, \Delta)$ at date $44$, site $w_{44} + \Delta_r$ ($\Delta_r \in J$):* Here $y$ sits at offset $\Delta_r \in \{\pm 512, \pm 513, \pm 1024\}$ (`BandOrder.Ordinary` at date $44$), and **`BandOrder.ending_exclusion`** ([Uniform2752InteriorBandExclusion](../../src/Uniform2752InteriorBandExclusion.lean), line 94) excludes any center label within 10 turns, giving `bill.Q gslot_r ≤ g_{f_{11}}` (`deduct = 0` suffices since `terminal` uses un-deducted $g_{f_{11}}^h / 2048^h$!).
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
        - Simultaneously, let us verify why $w_{b, s_b}(x) := \mathcal{W}_b^{\mathrm{raw}}(s_b \to x) / \mathrm{Boundary.scale}\;b\;c_b$ (from item 3) satisfies both `PhysicalDate` `up` and `PhysicalStep.cost` ([Uniform2752InteriorBandGroupAdvance](../../src/Uniform2752InteriorBandGroupAdvance.lean), lines 17–30):
          1. Since $\mathrm{Boundary.scale}\;b\;c_b = 16^{c_b - \mathrm{Boundary.centers}\;b} > 0$, $\mathrm{Boundary.scale}\;b\;c_b \cdot w_{b, s_b}(x) = \mathcal{W}_b^{\mathrm{raw}}(s_b \to x) = \mathrm{prog.w}\;b\;s_b\;x$ (exact equality for `up`!).
          2. In `sideCost` (`Uniform2752InteriorBandGroupAdvance.lean:19`), each active successor $x$ with $c' = x.\mathrm{count.val}$, $\mathrm{index}\;(b+1)\;c' = j_{\mathrm{idx}}$, $x.\mathrm{exceeded} = m_{\mathrm{adm}}$, and $\mathrm{side}\;x = t_{\mathrm{side}}$ contributes
             $$w_{b, s_b}(x) \cdot \mathrm{Boundary.scale}\;(b+1)\;c' \;=\; \mathcal{W}_b^{\mathrm{raw}}(s_b \to x) \cdot \frac{16^{c' - \mathrm{Boundary.centers}(b+1)}}{16^{c_b - \mathrm{Boundary.centers}\;b}}.$$
             - When $c_b < \mathrm{Boundary.centers}\;b$ (`T.k`), $16^{c_b - \mathrm{centers}\;b} = 1$ (`index b c_b = c_b`), so the core summands ($m_{\mathrm{blk}, b} < 5$) carry $16^{c' - \mathrm{centers}(b+1)} = K.\mathrm{ratio}^{h - M.l}$ matching `Matrix.coreParts` ([Uniform2752InteriorBandMatrix](../../src/Uniform2752InteriorBandMatrix.lean), line 119) verbatim, and the $m_{\mathrm{blk}, b} \ge 5$ tail summands carry $16^{c' - T.l} / 1 = K.\mathrm{ratio}^{p.2 - T.l} / K.\mathrm{ratio}^{c_b - T.k}$ matching `Core.tailCell` ([Uniform2752InteriorBandCore](../../src/Uniform2752InteriorBandCore.lean), lines 217–223) verbatim!
             - When $c_b \ge \mathrm{Boundary.centers}\;b$ (`T.k`, compressed row `index b c_b = T.k`), every summand is in the tail regime and carries the exact ratio $16^{c' - T.l} / 16^{c_b - T.k} = K.\mathrm{ratio}^{p.2 - T.l} / K.\mathrm{ratio}^{c_b - T.k}$ of `Core.tailCell` at entering count $c_b$, which is bounded upward by `physRow` at compressed row `min c_b T.k = T.k` (since `Core.tail` sums nonnegative `tailCell` contributions over all $c \in [T.k,\;\mathrm{before}\;b]$)!
          *(All `Boundary.scale` factors live solely inside `Inputs`'s `continuation p addr _ b s = scale b c_b * responseAt ...` — initialized at $\mathrm{scale}\;0\;c_0 = 1$ for $c_0 \le 28 < 29 = \mathrm{centers}\;0$ and absorbed at $b = 11$ by `Terminal.full : physGuard f_11 c_11 * 2^200 ≤ scale 11 c_11 * (qat (qvec v) (index 11 c_11)).1` — so `prog.init`, `prog.w`, `pathW`, and `prog.guard` themselves need zero external scale cancellation!)*
        - Finally, summing $(g_{f_{11}} / 2048)^h$ against the Step C `Column` prefactor $\sum_{h=0}^4 \sum_{\Delta \in J^h} \frac{N_{\mathrm{strict}}(c_{11}, h; \Delta)}{1020^{1 + c_{11} + h} \cdot h!} \cdot 2^{200}$ gives $\mathrm{prog.guard}\;s_{11}$, and multiplying by $\mathrm{prog.init}\;s_0$ from Step E(1) yields
          $$\Bigl(\mathrm{avg}\;\lambda a,\;\mathrm{avg}\;\lambda r,\;\sum_{x \in F(\tau)} \mathrm{descMass}\;k\;q\;x\;a\;r\Bigr) \cdot \bigl(u^q \cdot 2^{200}\bigr) \;\le\; \mathrm{prog.init}\;s_0 \cdot \bigl(\mathrm{pathW}\;\mathrm{prog.w}\;0\;\tau.1\;\tau.2 \cdot \mathrm{prog.guard}\;s_{11}\bigr) \;=\; \mathrm{prog.product}\;\tau,$$
          discharging `BandProof.pay`. Together with `BandProof` (`inputs := unpackedInputs k q c prev`, `prog`, `trace`, `checks`, `recur` from Theorem 3.1 + Theorem 4.2, `eval` from Theorem 4.2, `pay`), **`paidSound`** ([BandPort2752](BandPort2752.md) §2) proves `Sound affineKernel (fun k q => (P k q).sched selected)`. $\square$

---

## 4. Leaf J3 — Universal Packed-Evaluator Soundness (`cheapEval_sound`), Lean Cost Architecture, and 75-Pair Closure (`PairBound`, `PairTotal`, `jointPairs`)

This section closes **J3** with the Lean kernel cost designed in from the start:
1. It proves the **universal packed-evaluator soundness theorem `cheapEval_sound`** (§4.1–§4.2) once for all bands, showing that every `192`-bit-lane packed `cheapEval` run simultaneously discharges `BandProof.eval`, `BandProof.recur` (via Theorem 3.1), and `affineKernel k q c (previous k q c) ≤ y` without ever running `unpackedInputs.roundedValue` in the kernel.
2. It designs a **zero-hex-bloat, parallelizable 138-shard Lean architecture** (§4.3) that avoids the $247.8\;\mathrm{MB}$ literal blowup of pre-serialized `core_table` / `tail_table` blobs by computing and memoizing `core_table` and `tail_table` dynamically per shard from 4 tiny shared book mask modules (`192` `(book, support, day)` tables), 25 load tariff modules ($\le 8$ distinct coverages per load), and 25 Row-6 H-table modules.
3. It prints the **complete, SHA-256-verified 75-pair integer table `cs75`** (§4.4) and the exact assembly theorem `interior_joint_ticks_2752` (`2^20 * bill ≤ 2224520771`, $14{,}713{,}277$ ticks below $4271/2$).

### 4.1 Exact Lean specification of the 192-bit-lane packed step `cheapAdvance` and `cheapEval`

Mirror `operand`, `rhs`, `advance`, and `value` of `Uniform2754WorkerThreeInteriorCheap.py` (lines 352–466) directly in Lean `Nat` arithmetic (which uses GMP big-integer multiplication inside `decide +kernel`):

```lean
/-- Insert an n-lane zero gap after every 2n-lane row when tags = 2. -/
def insertRowGaps (word k n : ℕ) : ℕ :=
  (shifts k n).foldl
    (fun w (mask, sh) =>
      let lower := w &&& mask
      lower ||| ((w ^^^ lower) <<< sh))
    word

def operand (word k n tags : ℕ) : ℕ :=
  if tags = 2 then insertRowGaps word k n else word

/-- Reverse h = 0..n-1 into lanes n-1..0, rounding each child coordinate UP by 2^sh. -/
def rhs (vec : Vec) (n tags sh : ℕ) : ℕ :=
  let v := ((List.range n).reverse.zipIdx).foldl
    (fun acc (h, i) => acc + ((cdiv (at0 vec h).1 (2 ^ sh)) <<< (192 * i))) 0
  if tags = 1 then v
  else
    let e := ((List.range n).reverse.zipIdx).foldl
      (fun acc (h, i) => acc + ((cdiv (at0 vec h).2 (2 ^ sh)) <<< (192 * i))) 0
    let w := 192 * n
    v + (v <<< w) + (e <<< (2 * w))

def maxVec (L R : Vec) : Vec :=
  (L.zip R).map fun ((a, b), (c, d)) => (max a c, max b d)

def cheapAdvance (pm : PackedMat) (V : Flags) (f : ℕ) : Vec :=
  let left  := (lookup V (2 * f % 8)).getD []
  let right := (lookup V ((2 * f + 1) % 8)).getD left
  let high  := maxVec left right
  let top   := high.foldl (fun m (a, _) => max m a) 0
  let sh    := Nat.log2 top + 1 - 87   -- 0 when top < 2^86, else bitLength(top) - 87
  -- Group identical child vectors if desired, or sum the 3 products directly:
  let z :=
    (if pm.clear  = 0 then 0 else operand pm.clear  pm.k pm.n pm.tags * rhs left  pm.n pm.tags sh) +
    (if pm.setbit = 0 then 0 else operand pm.setbit pm.k pm.n pm.tags * rhs right pm.n pm.tags sh) +
    (if pm.tail   = 0 then 0 else operand pm.tail   pm.k pm.n pm.tags * rhs high  pm.n pm.tags sh)
  (List.range pm.k).map fun c =>
    let off := (if pm.tags = 1 then (c + 1) * pm.n - 1 else (3 * c + 2) * pm.n - 1) * 192
    let a := lane z off
    let b := if pm.tags = 1 then (if pm.marked then a else 0) else lane z (off + 192 * pm.n)
    (a <<< sh, b <<< sh)
```

Replacing `advance` by `cheapAdvance` and `BlockIn` by `PackedBlockIn` (holding `PackedMat` in place of `Op`) in `Uniform2752InteriorBandValue.value` at `den = 2^80`, `front = 2^224` defines `cheapEval (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Option ℕ`.

### 4.2 Universal proof of `cheapEval_sound` (zero carry + upward mantissa rounding)

Define integer vector domination `NVecLe (v₁ v₂ : Vec) : Prop := v₁.length = v₂.length ∧ ∀ h, (at0 v₁ h).1 ≤ (at0 v₂ h).1 ∧ (at0 v₁ h).2 ≤ (at0 v₂ h).2` (and `NFlagsLe`, `NChangesLe` analogously to §3.2), plus the structural invariant `VecOrdered (v : Vec) (n : ℕ) : Prop := v.length = n ∧ ∀ h, (at0 v h).2 ≤ (at0 v h).1`.

**Theorem 4.1 (`cheapAdvance_ge_advance`).** *Suppose `pm : PackedMat` satisfies $1 \le \mathrm{pm.n} \le 8$, $\mathrm{pm.tags} \in \{1, 2\}$, and every lane of `pm.clear`, `pm.setbit`, `pm.tail` is $< 2^{85}$, with zero in all lanes $\ge \mathrm{pm.k} \cdot \mathrm{pm.tags} \cdot \mathrm{pm.n}$. Suppose `NF CF : Flags` satisfy `NFlagsLe NF CF`, every vector in `CF` satisfies `VecOrdered v pm.n`, and when `pm.tags = 1 ∧ pm.marked = false` the marked coordinate `(at0 v h).2 = 0` for both children (`lo ≥ hi = q`, so no earlier block could exceed `lo`). Then `cheapAdvance pm CF f` satisfies `VecOrdered _ pm.n` and*

$$\mathrm{NVecLe}\;\bigl(\mathrm{advance}\;(\mathrm{unpack}\;\mathrm{pm})\;\mathrm{NF}\;f\bigr)\;\bigl(\mathrm{cheapAdvance}\;\mathrm{pm}\;\mathrm{CF}\;f\bigr).$$

*Proof.*
1. **Mantissa bound and upward shift:** Let `left`, `right` be the child vectors in `CF`, and `high = maxVec left right`. For every $h < n$, `(at0 left h).2 ≤ (at0 left h).1 ≤ top` and `(at0 right h).2 ≤ (at0 right h).1 ≤ top`. With `sh = bitLength(top) - 87` (truncated at `0`), $top < 2^{\mathrm{sh} + 87}$, so for every coordinate $a \le top$,
   $$m(a) \;:=\; \mathrm{cdiv}(a, 2^{\mathrm{sh}}) \;\le\; 2^{87} \qquad\text{and}\qquad a \;\le\; m(a) \cdot 2^{\mathrm{sh}}.$$
   Define the shifted child vectors `left'`, `right'` with entries `(m(a), m(b))`; notice `maxVec left' right'` has entries `(m(max a c), m(max b d))` because $a \mapsto \mathrm{cdiv}(a, 2^{\mathrm{sh}})$ is monotone nondecreasing!
2. **Exact polynomial convolution without carry across `192`-bit lanes:** Write $B = 2^{192}$.
   - *Case `tags = 1`:* `operand w k n 1 = ∑_{c < k} ∑_{h < n} w_{c,h} B^{c n + h}` and `rhs vec n 1 sh = ∑_{j < n} m(v_{n - 1 - j}) B^j`. In their product, the coefficient of $B^{c n + (n - 1)}$ (lane `(c + 1) * n - 1`) is $\sum_{h=0}^{n-1} w_{c,h} \cdot m(v_h)$ (since $(c' n + h) + j = c n + (n - 1)$ with $0 \le h, j < n$ forces $c' = c$ and $j = n - 1 - h$). Across all three summands (`clear`, `setbit`, `tail`), the maximum coefficient of any $B^r$ is bounded by
     $$3 \cdot n \cdot (2^{85} - 1) \cdot 2^{87} \;\le\; 3 \cdot 8 \cdot 2^{172} \;=\; 24 \cdot 2^{172} \;<\; 2^{177} \;\ll\; 2^{192} = B.$$
     Because every coefficient of $B^r$ is strictly below $B$, **zero carry occurs between any two `192`-bit lanes**, so `lane z ((c + 1) * n - 1)` equals the exact integer sum
     $$A_c \;:=\; \sum_{h=0}^{n-1} \Bigl(\mathrm{clear}_{c,h} \cdot m(L_{h,1}) + \mathrm{setbit}_{c,h} \cdot m(R_{h,1}) + \mathrm{tail}_{c,h} \cdot m(\max(L_{h,1}, R_{h,1}))\Bigr).$$
     When `pm.marked = true`, `unpackRow` places `(clear, setbit, tail)` into `(x, y, z)` (`(a, b, t) = (0, 0, 0)`), so `advRow left' right' (unpackRow pm c) = (A_c, A_c)`; when `pm.marked = false`, `unpackRow` places `(clear, setbit, tail)` into `(a, b, t)` (`(x, y, z) = (0, 0, 0)`), and since $L_{h,2} = R_{h,2} = 0$, `advRow left' right' (unpackRow pm c) = (A_c, 0)`.
   - *Case `tags = 2`:* `insertRowGaps` shifts row $c$'s $2n$ lanes `(tag = 0, tag = 1)` from base $2 c n$ to base $3 c n$, inserting $n$ zero lanes after row $c$ so `operand w k n 2 = ∑_{c < k} ∑_{t \in \{0,1\}} ∑_{h < n} w_{c,t,h} B^{(3c + t) n + h}`, while `rhs vec n 2 sh` places `v` at $B^0$, `v` at $B^n$, and `e` at $B^{2n}$. In their product:
     - At lane `(3c + 2) n - 1` (degree $3 c n + 2n - 1$), $(3 c' + t) n + h + (s n + j) = 3 c n + 2n - 1$ with $0 \le h, j < n$, $t \in \{0, 1\}$, $s \in \{0, 1, 2\}$ forces $h + j = n - 1$ and $3 c' + t + s = 3 c + 1$, whose unique solutions are $c' = c$ and $(t, s) \in \{(0, 1), (1, 0)\}$ — summing `(tag = 0) · v + (tag = 1) · v`, i.e. `a * l.1 + ... + new`!
     - At lane `(3c + 3) n - 1` (degree $3 c n + 3n - 1$), $3 c' + t + s = 3 c + 2$ forces $c' = c$ and $(t, s) \in \{(0, 2), (1, 1)\}$ — summing `(tag = 0) · e + (tag = 1) · v`, i.e. `a * l.2 + ... + new`!
     - Again every $B^r$ coefficient is at most $2 \cdot 3 \cdot n \cdot 2^{85} \cdot 2^{87} \le 48 \cdot 2^{172} < 2^{178} \ll 2^{192}$, so **zero inter-lane carry occurs**!
3. **Shift back and monotonicity:** Multiplying `(A_c, B_c) = advRow left' right' (unpackRow pm c)` by $2^{\mathrm{sh}}$ (`a <<< sh`) equals `advRow (2^sh * left') (2^sh * right') (unpackRow pm c)` by linearity of `advRow` (`max (2^sh α) (2^sh β) = 2^sh max α β`). Since `NF ≤ CF ≤ 2^sh * CF'`, monotonicity of `advRow` gives `NVecLe (advance (unpack pm) NF f) (cheapAdvance pm CF f)` and `VecOrdered`. $\square$

**Theorem 4.2 (`cheapEval_sound`).** *For every $(k, q, c, \mathrm{prev})$ and $y \in \mathbb{N}$, if `cheapEval k q c prev = some y`, then there exists $d \in \mathbb{N}$ such that:*
1. `(unpackedInputs k q c prev).roundedValue = some d`,
2. `affineKernel k q c prev = d` *and* `(unpackedInputs k q c prev).roundedValue = some (affineKernel k q c prev)` *(`BandProof.eval`!)*,
3. `RecurTarget` *holds for `unpackedInputs k q c prev` (`BandProof.recur`, by Theorem 3.1!)*, *and*
4. `affineKernel k q c prev ≤ y`.

*Proof (complete transcription specification of both existence of `d` and `d ≤ y`).*
1. **Why `value` has only one `Option` test:** In `Uniform2752InteriorBandValue.value` ([Uniform2752InteriorBandValue](../../src/Uniform2752InteriorBandValue.lean), lines 118–123), `advRow`, `advance`, `rounded`, `mixRow`, `addChange`, `flagStep`, and `blockStep` are all **total** functions returning pure values (`Vec` or `Flags × Changes`), with no `Option` failure path anywhere in the 11-block fold:
   ```lean
   let st := blocks.foldl (blockStep den front) ([(0, T0), (4, T4)], [])
   if st.2.isEmpty then
     some ((initial.zip ((lookup st.1 0).getD [])).foldl (fun s p => s + p.1 * p.2.2) 0)
   else none
   ```
   `cheapEval` has the exact same outer structure, replacing only `advance` inside `flagStep` by `cheapAdvance`:
   ```lean
   let stC := pblocks.foldl (cheapBlockStep (2^80) (2^224)) ([(0, T0), (4, T4)], [])
   if stC.2.isEmpty then
     some ((initial.zip ((lookup stC.1 0).getD [])).foldl (fun s p => s + p.1 * p.2.2) 0)
   else none
   ```
   where `blocks = pblocks.map unpackBlock` (`B_u.first = B_c.first`, `B_u.flags.map FlagIn.f = B_c.flags.map PackedFlagIn.f`, and for each paired flag `(fi_u, fi_c)`, `fi_u.locals.map Prod.fst = fi_c.locals.map Prod.fst` and `fi_u.mix = fi_c.mix`).
2. **Exact key-list invariance (`st.2.map Prod.fst = stC.2.map Prod.fst`) and existence of `d`:**
   Prove by induction across `flagStep` / `cheapFlagStep`, `addChange`, and `blockStep` / `cheapBlockStep` the joint invariant
   $$\mathrm{Inv}((\mathrm{NF}, \mathrm{NZ}), (\mathrm{CF}, \mathrm{CZ})) \;:=\; \mathrm{NFlagsLe}\;\mathrm{NF}\;\mathrm{CF} \;\wedge\; \mathrm{NChangesLe}\;\mathrm{NZ}\;\mathrm{CZ} \;\wedge\; \bigl(\forall (f, v) \in \mathrm{CF},\;\mathrm{VecOrdered}\;v\;n_{\mathrm{cur}}\bigr) \;\wedge\; \bigl(\forall (d, F) \in \mathrm{CZ},\;\forall (f, v) \in F,\;\mathrm{VecOrdered}\;v\;n_{\mathrm{cur}}\bigr)$$
   (where `NChangesLe NZ CZ` includes `NZ.map Prod.fst = CZ.map Prod.fst`, just as in `QChangesLe` of §3.2):
   - *Base:* `NF = CF = [(0, T0), (4, T4)]` (`VecOrdered _ 5` at block 10, book 3) and `NZ = CZ = []` (`[].map Prod.fst = []`).
   - *Flag step:* Given `(fi_u, fi_c)` with `fi_u = unpackFlag fi_c`, every `PackedMat` in `fi_c` satisfies `pm.n = n_cur ∈ {5, 8} ≤ 8` and lane bound `≤ 2^80 + 1 < 2^85` (`split_fast` divides $< 2^{169}$ by $2^{80}$, `tail_fast` has $< 2^{81}$), and when `pm.tags = 1 ∧ pm.marked = false`, `lo ≥ hi = q`, so every earlier block in the fold also had `lo' ≥ hi'` and inductively kept all `.2` coordinates equal to `0`. Hence Theorem 4.1 gives `NVecLe` and `VecOrdered _ pm.k` (`pm.k = n_next` for the next block!) on `a` vs `aC` and on every entry of `extra` vs `extraC`. Moreover:
     $$\mathrm{extra.map}\;\mathrm{Prod.fst} \;=\; \mathrm{NZ.map}\;\mathrm{Prod.fst} \mathbin{++} \mathrm{fi\_u.locals.map}\;\mathrm{Prod.fst} \;=\; \mathrm{CZ.map}\;\mathrm{Prod.fst} \mathbin{++} \mathrm{fi\_c.locals.map}\;\mathrm{Prod.fst} \;=\; \mathrm{extraC.map}\;\mathrm{Prod.fst}.$$
     - If `first = true`, both `flagStep` and `cheapFlagStep` emit `[]` as their outgoing change list (`.map Prod.fst = []`), and `rounded (2^80 * 2^224)` preserves `NVecLe` and `VecOrdered` (since `a ≤ b ⇒ cdiv a D ≤ cdiv b D`).
     - If `first = false`, both map `(fun dv => (dv.1, rounded (2^80) dv.2))`, preserving `.map Prod.fst`, `NVecLe`, and `VecOrdered`.
   - *`addChange` step:* For any `Z_1, Z_2` with `Z_1.map Prod.fst = Z_2.map Prod.fst` and any key `d`, `(Z_1.find? (·.1 == d)).isSome = (d ∈ Z_1.map Prod.fst) = (d ∈ Z_2.map Prod.fst) = (Z_2.find? (·.1 == d)).isSome`. In the `some` branch, `(addChange Z_i d f v_i).map Prod.fst = Z_i.map Prod.fst`; in the `none` branch, `(addChange Z_i d f v_i).map Prod.fst = Z_i.map Prod.fst ++ [d]`. Thus `addChange` preserves `NZ.map Prod.fst = CZ.map Prod.fst` and `NChangesLe`!
   - *Unfolding `cheapEval = some y`:* After folding all 11 blocks, `Inv st stC` holds, so `st.2.map Prod.fst = stC.2.map Prod.fst`, and therefore
     $$\mathrm{st.2.isEmpty} \;=\; (\mathrm{st.2.map}\;\mathrm{Prod.fst}).\mathrm{isEmpty} \;=\; (\mathrm{stC.2.map}\;\mathrm{Prod.fst}).\mathrm{isEmpty} \;=\; \mathrm{stC.2.isEmpty}.$$
     Because `cheapEval k q c prev = some y`, `stC.2.isEmpty` cannot be `false` (else `if false then ... else none` evaluates to `none = some y`, contradiction!). Hence `stC.2.isEmpty = true`, so `st.2.isEmpty = true` as well! Defining
     $$d \;:=\; \bigl(\mathrm{initial.zip}\;((\mathrm{lookup}\;\mathrm{st}.1\;0).\mathrm{getD}\;[])\bigr).\mathrm{foldl}\;(\lambda s\;p,\;s + p.1 * p.2.2)\;0,$$
     the `if st.2.isEmpty` in `(unpackedInputs k q c prev).roundedValue` reduces by `if_pos` to **`some d`**, proving (1)!
3. **Deducing (2), (3), and (4):**
   - From (1), `affineKernel k q c prev = ((unpackedInputs k q c prev).roundedValue).getD 0 = (some d).getD 0 = d`, giving (2).
   - Applying Theorem 3.1 (`recurTarget_of_some`) to `(unpackedInputs k q c prev).roundedValue = some d` immediately gives (3) (`RecurTarget`).
   - Finally, from `NFlagsLe st.1 stC.1` at flag `0`, `v_u := (lookup st.1 0).getD []` and `v_c := (lookup stC.1 0).getD []` satisfy `NVecLe v_u v_c`, i.e., `v_u.length = v_c.length` and `(at0 v_u i).2 ≤ (at0 v_c i).2` for all $i$. Since every entry of `initial` is nonnegative, `List.foldl` monotonicity over `initial.zip v_u` vs `initial.zip v_c` gives $d \le y$, proving (4). $\square$

### 4.3 Lean Module Architecture and Cost Design (Zero Multi-MB Hex Literals)

A naive serialization of the 792 `core_table`s and 1,664 `tail_table`s as Lean hex literals would emit $194.6 + 53.2 = 247.8\;\mathrm{MB}$ of `.lean` source (and unpacked `ValueCheck` bands would emit $\sim 10\;\mathrm{GB}$). We eliminate **100% of those hex literals** by exploiting the factorized structure of the computation:

1. **Shared data and soundness modules (`55` small modules — `54` data tables + `1` universal soundness module, $< 1.5\;\mathrm{MB}$ total source, compiled once):**
   - `Uniform2752InteriorBandMaskBook0..3.lean` (4 files): The **192** valid `(book, support, day)` word-law `MaskTab` tables (`4` books $\times$ $[16 \text{ supports with } \mathrm{day} = -1,\text{ plus } 32 \text{ pairs with bit } d \in \mathrm{support}] = 4 \times 48 = 192$ tables), computed or checked once against `Core.masks` ([Uniform2752InteriorBandCore](../../src/Uniform2752InteriorBandCore.lean), line 106; cf. `CoreCheck.lean` already on `main`). Each field is $64$ bits (`R.FIELD`), so all 192 tables fit in $< 350\;\mathrm{KB}$ total across 4 files.
   - `Uniform2752InteriorBandTariffs_q4..q28.lean` (25 files, one per load $q$): Each load $q$ uses at most **8 distinct required coverages** `c ∈ Wave.coverage q z_q u_q d_q` (just as `RatesCheck.lean`, lines 15–22, prebinds `T243..T250` for $q = 6$!), plus `TransportCheck.FN` and `TransportCheckG.FG` (already compiled on `main`!). Prebinding those $\le 8$ `Tariff` records per load eliminates repeated `Words.polynomial` / `tariff` work across all bands of load $q$.
   - `Uniform2752InteriorBandHTable_q4..q28.lean` (25 files, one per load $q$): The Row-6 non-triple H-table ($208 \times 3 \times 7 = 4{,}368$ integers of $\le 224$ bits per load, $\sim 35\;\mathrm{KB}$ per file), certified once per load $q$ against `SieveBoundAll` + `SieveBinsLookup` (§3.3.2).
   - `Uniform2752InteriorBandCheapSound.lean` (1 file, $\sim 450$ lines, zero `decide`): Contains `PackedMat`, `unpack`, `unpackedInputs`, `affineKernel`, `RecurTarget` (`recurTarget_of_some`, Theorem 3.1), `cheapAdvance`, `cheapEval`, and `cheapEval_sound` (Theorems 4.1–4.2), plus `Draws` / `BandProof` instantiation (§3.4).

2. **Leaf evaluation shards (`138` tiny modules, $\le 100$ bands per shard, $< 8\;\mathrm{KB}$ source each, $< 10\;\mathrm{s}$ and $< 2\;\mathrm{GB}$ RAM per shard):**
   - Partition each of the 75 $(k, q)$ pairs into chunks of at most **100 bands** (`Uniform2752InteriorBandPairCert_<k>_<q>_<s>.lean`). Across all 75 pairs (9,704 bands total; largest single pair $(k = 0, q = 21)$ has 241 bands, which splits into 3 shards of $100, 100, 41$ bands), this gives **138 shards** with:
     - $\max$ bands per shard: **100**;
     - $\max$ distinct `core_table` shapes in one shard: **139**;
     - $\max$ distinct `tail_table` shapes in one shard: **157**.
   - Inside each shard's pure Lean evaluator `shardCheapSum`, build a local `Std.HashMap` / `RBMap` (or sorted `Array` table over the shard's $\le 139$ core shapes and $\le 157$ tail shapes) that computes `core_table` and `tail_table` **at runtime inside GMP `Nat` arithmetic** once per shape in the shard, then runs `cheapEval` on the shard's $\le 100$ bands and sums their outputs:
     ```lean
     theorem shard_0_21_0 :
         shardCheapSum 0 21 0 100 = some 0x... := by
       decide +kernel
     ```
   - **Measured work per shard and harmonized total cost budget:** $\le 100$ bands $\times \sim 160$ `cheapAdvance` calls $= \le 16{,}000$ GMP big-integer multiplications ($\sim 4{,}000$-bit operands) plus $\le 139$ `core_table` builds. Even in interpreted Python, 241 bands (2.4 shards) take $15.27\;\mathrm{s}$; in Lean 4's C/GMP kernel (`decide +kernel`), each 100-band shard takes **$2\text{--}8\;\mathrm{s}$** ($\le 0.4$ thread-hours across all 138 leaf shards), while the 55 shared modules (54 mask/tariff/H-table data modules plus `Uniform2752InteriorBandCheapSound.lean`) and the 75 `onePair` checks take $\le 0.6$ thread-hours, for a **combined total of $< 1.0$ thread-hour** (matching §1.1, fully parallel across cores, zero `maxRecDepth` / AST blowup because each shard theorem statement contains only one integer RHS!).

### 4.4 Complete SHA-256-Verified 75-Pair Ceiling Table `cs75` and Final Closure

For each $(k, q) \in \mathrm{Fin}\;3 \times \{4, \dots, 28\}$, summing the shard theorems of $(k, q)$ and applying Theorem 4.2 (`cheapEval_sound`) gives `pairY affineKernel k q ≤ Y_{k,q}`, where $Y_{k,q}$ is the exact sum of the 20-bit affine numerators of `cases selected k q` (SHA-256 digest `6d6bd54d6aa88b08c88abf1a5d0f18d1825fce12337949aa73c11dedd5a5dbed`, verified against `Uniform2754WorkerThreeInteriorCheap.sha256`). Applying `onePair` ([BandPort2752](BandPort2752.md) §2) with `weight_<k>_<q> : W k q = (a_{k,q} : ℚ) / b_{k,q}` from `Uniform2752InteriorBandTicks_q4..q28.lean` checks the single natural-number inequality

$$a_{k,q} \cdot Y_{k,q} \;\le\; \mathrm{cs75}(k, q) \cdot b_{k,q} \cdot \bigl((16 \cdot 2^k)^q \cdot 2^{200}\bigr)$$

by `decide +kernel` once per $(k, q)$ pair (75 trivial big-int checks total!), discharging `PairBound affineKernel cs75`.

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
- `PairTotal cs75 2224520771`: $2{,}220{,}768{,}243 + 3{,}752{,}528 = 2{,}224{,}520{,}771 \le 2{,}224{,}520{,}771$ (discharged in milliseconds by `norm_num` / `decide +kernel`).

Finally, instantiating `jointPairs` ([BandPort2752](BandPort2752.md) §2) with `P` (§2.2), `covers_P : Covers P` (Theorem 2.1), `drawPaid_P : DrawPaid P affineKernel` (§3.4), `pairBound_cs75 : PairBound affineKernel cs75`, and `pairTotal_cs75 : PairTotal cs75 2224520771` proves

$$2^{20} \cdot \mathrm{Ordinary2754.Triple.Repair.Lag.Physical.totalCost}\;\mathrm{exactRows} \;\le\; 2{,}224{,}520{,}771,$$

and `interior_joint_2752` (§1.2) divides by $2^{20}$ to yield

$$\mathrm{Ordinary2754.Triple.Repair.Lag.Physical.totalCost}\;\mathrm{exactRows} \;\le\; \frac{4271}{2}$$

with **$14{,}713{,}277$ ticks ($14.031674\;\mu\mathrm{G}$) of margin** to spare.

---

## 5. Summary Checklist Against `WrittenCoverage2752.md` Gaps

| Leaf | Gap named in `WrittenCoverage2752.md` | How closed in this specification |
|---|---|---|
| **J1** | Cover & `dom` proved on `Bands.cases selected` (9,704) rather than `InteriorFold.cases` (21,114); no bridge stated | `jointPairs` calls `InteriorFoldRows.joint_of_rows` directly to prove $2^{20} \cdot \mathrm{bill} \le 2{,}224{,}520{,}771$; §1.2 bridges in 3 lines to $\mathrm{bill} \le 4271/2$ (`images2752_low_bill`) and $2^{20} \cdot \mathrm{bill} \le 2{,}530{,}580{,}843$ (`images2752_low_bill_of_bands`) with zero $9{,}704 \leftrightarrow 21{,}114$ case-set translation |
| **J1** | Description type, key, and mass were prose only | §2.1–§2.2 give explicit finite Lean type `Desc k q` (with automatic `DecidableEq`, `Fintype`), `descKey`, `Realized`, `descMass`, and `P k q : PathsAt (Desc k q) k q` |
| **J1** | Cover proof rested on uncited paper lemmas (`Interior` §§3–4, `First` 1a/3a, `Sites` §2) | §2.3–§2.4 prove `covers_P : Covers P` by exact product factorization over $(a, r)$ wiring the Lean theorems already proved on `main`: `Sieve.Large.route` / `demand_bound`, `Sieve.Small.physical_cover`, `Cover.pre_slots`, `Cover.covered_cells`, `Words.polynomial_cover`, `Cover.late_term`, `Near.first_X` / `first_O` / `first_D` / `first_A`, `GuardMask.guard_select`, `Near.sep44` / `sep45`, plus explicit proofs of strict OR-growth on minimal guard permutations and date lower bound $j \ge 5 - k$ |
| **J2** | `Kernel` `f` was not fixed; none of the `BandProof` fields (`inputs`, `prog`, `trace`, `checks`, `recur`, `eval`, `pay`) were proved | §3.1 fixes `affineKernel` via `unpack : PackedMat → Op` (`den = 2^80, front = 2^224`); §3.2 proves `RecurTarget` universally (~110 lines, zero `decide`); §3.3 proves `Ends`, `MixFit (2^224)`, and `EntryFit (2^80)` (including the 5-line exact integer proof of 20-bit affine exclusion, Lemma 3.2); §3.4 constructs finite `BandState` ($72{,}384$ states), `prog`, `trace`, `PhysicalDate` (`physical_program`), and whole-fiber `pay` (`Program.trace_pay` + `Law.avg_draw`/`avg_bucket_draw` + `Labels.chain_bound` + `Encoded.grid_sweep` + `Layout.priced_sel` + `Fanout.physical_bill` + `Arrival.law_bound`) |
| **J3** | Per-case kernel certificates missing; unpacked scalar evaluation blows up Lean build time / source size | §4.1–§4.2 prove universal `cheapEval_sound` (zero inter-lane carry $< 2^{178} \ll 2^{192}$, upward $2^{\mathrm{sh}}$ mantissa rounding) so one `cheapEval` reduction discharges `BandProof.eval`, `BandProof.recur`, and `affineKernel ≤ y`; §4.3 eliminates $247.8\;\mathrm{MB}$ hex literals via dynamic per-shard `core_table`/`tail_table` memoization across 138 small shards ($\le 100$ bands, $< 8\;\mathrm{KB}$, $< 10\;\mathrm{s}$ each); §4.4 gives the SHA-256-verified 75-pair table `cs75` summing to $2{,}224{,}520{,}771$ ticks ($14.031674\;\mu\mathrm{G}$ below $4271/2$) |
