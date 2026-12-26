import Uniform2752FinalPStatusMix
import Uniform2752FinalPProductStore

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart; A40 7.2): the definitions of the physical lane cost page
`CstPhys k q : ChainDetailed.Page` of the Product cells, for every `k : Fin 3` and `q : ℕ`.
Everything is in `ℚ` (and `ℚ≥0` for finite suprema); no real supremum.
* `sparseSets`, `minSparseMass p key S d : ℚ≥0` the least `Sparse` bound on `S` (Alias29ContactsSparse 12):
  the supremum of `T.card * 2^(44-d)` over the admissible subsets `T`;
  `sparse_minSparseMass`: `Sparse p key S d (minSparseMass p key S d)`.
* `minHistoryMass k j S g` the least mass `M` of `Paired.History` (Alias29ContactsPairStatus 48)
  for the status `g` on `S`: `Sparse` at `4 j` (centered), `(u-1)` times `Sparse` at 0 with key
  `Prod.fst` (pending), `prepaid rad mark` times `Sparse` at `4a+i+1` (released).
* `suffixMass`, `suffixAdded`: `Lanes.mass` and `Lanes.cost` of `Reentry.future` from block `j`.
* `laneTheta q k_end r`: the lane-`r` guard threshold at the terminal count `k_end`.
* `suffixScoreAt k a v j r : ℚ≥0`: the suffix `Moment.fee` score of the tuple `a` of cores
  (lane shifted by `suffixAdded` if `fullFrom` holds from `j`, else lane 0).
* `validWitness k q j s w`: `w = (z, o, S)` realises the mixed state `s` at block `j`
  (`statusToMix`), with nonempty sets and `Paired.History` at the least masses.
* `rawCstPhys k q j s r` (the normalised supremum over valid ordinary histories) and
  `CstPhys k q` (the `w`-chord between `w = 0` and `w = M` at blocks 4 to 10).
* `rawCstPhys_nonneg`, `CstPhys_nonneg`.
Changes against the sheet: no `if den = 0` (division by zero is zero in `ℚ≥0`); `Paired.prepaid` (the tariff of Alias29ContactsPairTariff 11) is
used where the sheet writes `DeltaReturn.prepaid`; `Sparse`, `avg`, `future` and `History` are
written with their `Reentry` or `Paired` prefix, because `Sparse` and `Page` also exist in
`ChainDetailed`.
The hypotheses are jointly satisfiable: the definitions have none; the lemmas hold for every
`k`, `q`, `j`, `s`, `r`. -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

/-- The admissible subsets for `Sparse`: same key, same directions from step `d` on. -/
def sparseSets {X K : Type} (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) :
    Finset (Finset X) :=
  @Finset.filter (Finset X)
    (fun T => ∀ x ∈ T, ∀ y ∈ T, key x = key y ∧
      ∀ i, d ≤ i → i < 44 → (p x).dir i = (p y).dir i)
    (Classical.decPred _) S.powerset

theorem mem_sparseSets {X K : Type} (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ)
    (T : Finset X) :
    T ∈ sparseSets p key S d ↔ T ⊆ S ∧ ∀ x ∈ T, ∀ y ∈ T, key x = key y ∧
      ∀ i, d ≤ i → i < 44 → (p x).dir i = (p y).dir i := by
  unfold sparseSets
  rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_powerset]

/-- Exact least `Sparse` upper bound `M` on `S`. -/
def minSparseMass {X K : Type} (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) : ℚ≥0 :=
  (sparseSets p key S d).sup (fun T => (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - d))

theorem sparse_minSparseMass {X K : Type}
    (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) :
    Reentry.Sparse p key S d (minSparseMass p key S d : ℚ) := by
  intro T hT cond
  have hmem : T ∈ sparseSets p key S d := (mem_sparseSets p key S d T).mpr ⟨hT, cond⟩
  have h : (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - d) ≤ minSparseMass p key S d :=
    Finset.le_sup (f := fun T : Finset X => (T.card : ℚ≥0) * (2 : ℚ≥0) ^ (44 - d)) hmem
  exact_mod_cast h

/-- Exact least `Paired.History` mass `M` on `S`. -/
def minHistoryMass (k : Fin 3) (j : ℕ) (S : Finset (Reentry.Core k)) (g : Paired.Status) : ℚ≥0 :=
  match g with
  | .centered => minSparseMass (Reentry.routeOf k) Reentry.blank S (4 * j)
  | .pending =>
      ((Event.width k - 1 : ℕ) : ℚ≥0) *
        minSparseMass (Reentry.routeOf k) Prod.fst S 0
  | .released a i rad mark =>
      (Paired.prepaid rad mark : ℚ≥0) *
        minSparseMass (Reentry.routeOf k) Reentry.blank S (4 * a + i + 1)

/-- Suffix product of `frac` from block `j` to `10`. -/
def suffixMass (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) (j : ℕ) (y : Reentry.Strip (Fin q)) : ℚ :=
  Lanes.mass (Reentry.future (Reentry.routeOf k ∘ a) v j y)

/-- Suffix activation count from block `j` to `10`. -/
def suffixAdded (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) (j : ℕ) (y : Reentry.Strip (Fin q)) : ℕ :=
  Lanes.cost (Reentry.future (Reentry.routeOf k ∘ a) v j y)

/-- Lane-`r` guard threshold at block 11 for the terminal active center count `k_end`. -/
def laneTheta (q k_end r : ℕ) : ℚ :=
  if r = 0 ∨ k_end = 0 then 0
  else
    (Moment.width / Load.unitCap 0) * (16 : ℚ) * (2 : ℚ) ^ 44 *
      ((k_end : ℚ) / (q : ℚ)) * (2 : ℚ) ^ r / (2 : ℚ) ^ 16

/-- Per-configuration suffix `Moment.fee` score from block `j` to `11` at lane `r`. -/
def suffixScoreAt (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) (j r : ℕ) : ℚ≥0 :=
  let p := Reentry.routeOf k ∘ a
  let k_end := (Reentry.paths p).count ((fromRoute v).cursor 44)
  let val : ℚ :=
    Reentry.avg fun y : Reentry.Strip (Fin q) =>
      let m_suf := suffixMass k a v j y
      let r_end :=
        if Reentry.fullFrom p (fromRoute v) j then
          cl r (suffixAdded k a v j y : ℤ)
        else 0
      let θ_end := laneTheta q k_end r_end
      (Reentry.guardLaw (Fin q)).ev fun c =>
        Moment.fee (m_suf * θ_end) (m_suf * (Reentry.guardData p).g v c)
  ⟨max 0 val, le_max_left 0 val⟩

/-- Admissible finite witness `(z, o, S)` at `(k, q, j, s)`. -/
def validWitness (k : Fin 3) (q j : ℕ) (s : Mix.State)
    (w : Reentry.Core k × (Fin q → OrdStatus j) × (Fin q → Finset (Reentry.Core k))) : Prop :=
  let z := w.1
  let g := fun h => (w.2.1 h).toStatus
  let S := w.2.2
  statusToMix j g = s ∧
  (∀ h, (S h).Nonempty) ∧
  (∀ h, Paired.History (Reentry.routeOf k) Prod.fst
    (fromRoute (Reentry.coreWord k z)) (S h) j
    (minHistoryMass k j (S h) (g h) : ℚ) (g h))

/-- Normalised `Moment.fee` supremum at `(k, q, j, s, r)` over valid ordinary histories. -/
def rawCstPhys (k : Fin 3) (q j : ℕ) (s : Mix.State) (r : ℕ) : ℚ :=
  if j ≤ 11 ∧ r ≤ 48 then
    let W := univ.filter (validWitness k q j s)
    let supVal : ℚ≥0 := W.sup fun w =>
      let z := w.1
      let g := fun h => (w.2.1 h).toStatus
      let S := w.2.2
      let den : ℚ≥0 := ∏ h : Fin q, minHistoryMass k j (S h) (g h)
      (∑ a ∈ Fintype.piFinset S, suffixScoreAt k a (Reentry.coreWord k z) j r) / den
    (2 : ℚ) ^ (40 + 12 * (11 - j)) * rho ^ (slack q s + s.h) * (supVal : ℚ)
  else 0

/-- The physical lane cost page of the Product cell with `q` helpers over core family `k`,
with the linear `w`-chord across `0 < s.w < M` at blocks 4 to 10. -/
def CstPhys (k : Fin 3) (q : ℕ) : ChainDetailed.Page :=
  fun j s r =>
    let M := min q 9 - s.k - s.x - s.y - s.h
    if 4 ≤ j ∧ j ≤ 10 ∧ 0 < s.w ∧ s.w < M then
      (((M - s.w : ℕ) : ℚ) / (M : ℚ)) * rawCstPhys k q j { s with w := 0 } r +
        ((s.w : ℚ) / (M : ℚ)) * rawCstPhys k q j { s with w := M } r
    else
      rawCstPhys k q j s r

theorem rawCstPhys_nonneg (k : Fin 3) (q j : ℕ) (s : Mix.State) (r : ℕ) :
    0 ≤ rawCstPhys k q j s r := by
  unfold rawCstPhys
  split_ifs
  · have h : (0 : ℚ) ≤ rho := by unfold rho; norm_num
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h _)) (NNRat.coe_nonneg _)
  · exact le_rfl

theorem CstPhys_nonneg (k : Fin 3) (q : ℕ) (j : ℕ) (s : Mix.State) (r : ℕ) :
    0 ≤ CstPhys k q j s r := by
  unfold CstPhys
  dsimp only
  split_ifs
  · exact add_nonneg (mul_nonneg (by positivity) (rawCstPhys_nonneg _ _ _ _ _))
      (mul_nonneg (by positivity) (rawCstPhys_nonneg _ _ _ _ _))
  · exact rawCstPhys_nonneg _ _ _ _ _

#print axioms sparse_minSparseMass
#print axioms rawCstPhys_nonneg
#print axioms CstPhys_nonneg
end
end Uniform2754.ChainDetailed.Product
