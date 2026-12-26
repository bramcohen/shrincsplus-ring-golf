import Uniform2752FinalPCstDefs
import Uniform2752FinalPCoreQuotaV2

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart in the old work): the version-2 cost page of the Product cell,
from the A43 note section 2.2: `rhoNN`, `blockThetaV2`, `suffixScoreAtV2`, `QuietHistory`
(with the off-center clause at `4 * j`), `Pinned4`, `Pinned4P`, `CoupledPair4`, `SlotModeV2`, `WitnessV2`,
`activePairSlots`, `witnessNPend`, `witnessDen`, `inWitnessSupport`, `witnessSupport`,
`validWitnessV2`, `rawCstPhysV2`, `ExactOffers`, `cstPhysV2Aux`, `CstPhysV2`,
`CstPhysV2_eleven`, `CstPhysV2_step`.
Changes from the note: in `CstPhysV2_step` the line `dsimp only` (it made no progress) is removed, and the closing
`hpage` / `simp only [hpage]` / `field_simp` is replaced by `simp only [if_true, if_pos hle, hrem_eq]`.
`Pinned4` is as in the note (it has no same-site clause; the transfer lemma that needs one is a
separate module). `Pinned4P` (moved here from `ModelRecurV2`) carries the common depth-4 prefix `p`; the
`pinned4` clause of `validWitnessV2` is `∃ p, Pinned4P k z j p (S h)`, so every pinned helper set has a
common depth-4 site.
The hypotheses of `CstPhysV2_step` are `j < 11` and `r <= 48`, jointly satisfiable (any such `j`, `r`);
the definitions carry none. -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section

/-- [NEW] Refund factor `ρ = 40/39` as a nonnegative rational `ℚ≥0` (`rho` is at `ProductStore.lean:55`). -/
def rhoNN : ℚ≥0 := ⟨40 / 39, by norm_num⟩

@[simp] theorem coe_rhoNN : (rhoNN : ℚ) = rho := by
  unfold rhoNN rho; rfl

/-- [NEW] Exact rational block-`j` threshold (unscaled by `m_suf`, negative entry exponent). -/
def blockThetaV2 (k : Fin 3) (q : ℕ) (a : Fin q → Reentry.Core k) (v : Word44) (j r : ℕ) : ℚ :=
  let p := Reentry.routeOf k ∘ a
  if r = 0 ∨ ¬ Reentry.fullFrom p (fromRoute v) j then 0
  else
    let k_end := (Reentry.paths p).count ((fromRoute v).cursor 44)
    laneTheta q k_end r * ((2 : ℚ) ^ (-(Reentry.suffixEntries k a v j : ℤ))) *
      Reentry.stageFactor k a v j

/-- [NEW] Per-tuple suffix `Moment.fee` score from block `j` to `11` at lane `r`. -/
def suffixScoreAtV2 (k : Fin 3) {q : ℕ}
    (a : Fin q → Reentry.Core k) (v : Word44) (j r : ℕ) : ℚ≥0 :=
  let p := Reentry.routeOf k ∘ a
  let θ := blockThetaV2 k q a v j r
  let val : ℚ :=
    Reentry.avg fun y : Reentry.Strip (Fin q) =>
      let m_suf := suffixMass k a v j y
      (Reentry.guardLaw (Fin q)).ev fun c =>
        Moment.fee θ (m_suf * (Reentry.guardData p).g v c)
  ⟨max 0 val, le_max_left 0 val⟩

/-- [NEW] Pending helper off-root at `t = 0`, off-center at `4 * j`, and `.dark` on all `b' < j`. -/
def QuietHistory (k : Fin 3) (z : Reentry.Core k) (j : ℕ)
    (S : Finset (Reentry.Core k)) : Prop :=
  let w := fromRoute (Reentry.coreWord k z)
  S.Nonempty ∧
  Reentry.Sparse (Reentry.routeOf k) Prod.fst S 0 ((2 : ℚ) ^ 44) ∧
  ∀ x ∈ S, x.1 ≠ z.1 ∧ (Reentry.routeOf k x).site (4 * j) ≠ w.site (4 * j) ∧
    ∀ b' < j, Reentry.Models (Reentry.routeOf k x) w (4 * b') .dark

/-- [NEW] Depth-`4`-pinned pending helper on `4 ≤ j ≤ 11` (mass `2^40`, `0` pending refund exponent). -/
def Pinned4 (k : Fin 3) (z : Reentry.Core k) (j : ℕ)
    (S : Finset (Reentry.Core k)) : Prop :=
  let w := fromRoute (Reentry.coreWord k z)
  S.Nonempty ∧
  Reentry.Sparse (Reentry.routeOf k) Reentry.blank S 4 ((2 : ℚ) ^ 40) ∧
  ∀ x ∈ S, x.1 ≠ z.1 ∧ (Reentry.routeOf k x).site (4 * j) ≠ w.site (4 * j) ∧
    ∀ b' < j, Reentry.Models (Reentry.routeOf k x) w (4 * b') .dark

/-- `Pinned4` with the depth-4 prefix `p` carried, as in `CoupledPair4`. -/
def Pinned4P (k : Fin 3) (z : Reentry.Core k) (j : ℕ) (p : Reentry.Prefix4 k)
    (S : Finset (Reentry.Core k)) : Prop :=
  Pinned4 k z j S ∧ ∀ x ∈ S, x.1 = p.1 ∧ Reentry.read (Reentry.routeOf k x) 0 4 = p.2

/-- [NEW] Coupled depth-`4` pending pair `(h₁, h₂)` on `4 ≤ j ≤ 11`, indexed by off-root depth-`4`
prefixes `p₄ : Prefix4 k` (`(u - 1) * 16` active prefixes, each slice `≤ 2^40`, total denominator
`(u - 1) * 2^44 * 2^40`, `+1` pending refund exponent). -/
def CoupledPair4 (k : Fin 3) (z : Reentry.Core k) (j : ℕ)
    (A B : Reentry.Prefix4 k → Finset (Reentry.Core k)) : Prop :=
  let w := fromRoute (Reentry.coreWord k z)
  (∃ p₄ : Reentry.Prefix4 k, (A p₄).Nonempty ∧ (B p₄).Nonempty) ∧
  ∀ p₄ : Reentry.Prefix4 k,
    (p₄.1 = z.1 → A p₄ = ∅ ∧ B p₄ = ∅) ∧
    Reentry.Sparse (Reentry.routeOf k) Reentry.blank (A p₄) 4 ((2 : ℚ) ^ 40) ∧
    Reentry.Sparse (Reentry.routeOf k) Reentry.blank (B p₄) 4 ((2 : ℚ) ^ 40) ∧
    (∀ x ∈ A p₄, x.1 = p₄.1 ∧ Reentry.read (Reentry.routeOf k x) 0 4 = p₄.2 ∧
      (Reentry.routeOf k x).site (4 * j) ≠ w.site (4 * j) ∧
      ∀ b' < j, Reentry.Models (Reentry.routeOf k x) w (4 * b') .dark) ∧
    (∀ y ∈ B p₄, y.1 = p₄.1 ∧ Reentry.read (Reentry.routeOf k y) 0 4 = p₄.2 ∧
      (Reentry.routeOf k y).site (4 * j) ≠ w.site (4 * j) ∧
      ∀ b' < j, Reentry.Models (Reentry.routeOf k y) w (4 * b') .dark)

/-- [NEW] Finite witness-slot mode carrier built from sums/products so `Fintype` and `DecidableEq`
synthesize automatically (allowing up to `4` coupled pairs `m : Fin 4`, closing `F8` Case 2 `a = 2`). -/
abbrev SlotModeV2 : Type := Unit ⊕ (Unit ⊕ (Unit ⊕ (Fin 4 ⊕ Fin 4)))

def SlotModeV2.history : SlotModeV2 := Sum.inl ()
def SlotModeV2.quiet : SlotModeV2 := Sum.inr (Sum.inl ())
def SlotModeV2.pinned4 : SlotModeV2 := Sum.inr (Sum.inr (Sum.inl ()))
def SlotModeV2.pairFst (m : Fin 4) : SlotModeV2 := Sum.inr (Sum.inr (Sum.inr (Sum.inl m)))
def SlotModeV2.pairSnd (m : Fin 4) : SlotModeV2 := Sum.inr (Sum.inr (Sum.inr (Sum.inr m)))

def SlotModeV2.isSingle ( md : SlotModeV2 ) : Bool :=
  decide (md = SlotModeV2.history ∨ md = SlotModeV2.quiet ∨ md = SlotModeV2.pinned4)

/-- [NEW] Finite witness carrier `(z, o, mode, S, pairA, pairB)` with automatic `Fintype` & `DecidableEq`. -/
abbrev WitnessV2 (k : Fin 3) (q j : ℕ) : Type :=
  Reentry.Core k ×
  (Fin q → OrdStatus j) ×
  (Fin q → SlotModeV2) ×
  (Fin q → Finset (Reentry.Core k)) ×
  (Fin 4 → Reentry.Prefix4 k → Finset (Reentry.Core k)) ×
  (Fin 4 → Reentry.Prefix4 k → Finset (Reentry.Core k))

/-- [NEW] Active coupled-pair indices `m : Fin 4` used by witness `w`. -/
def activePairSlots {k : Fin 3} {q j : ℕ} (w : WitnessV2 k q j) : Finset (Fin 4) :=
  let mode := w.2.2.1
  univ.filter fun m : Fin 4 => (univ.filter fun h : Fin q => mode h = SlotModeV2.pairFst m).Nonempty

/-- [NEW] Pending refund exponent `n_pend` (`1` per `.quiet` slot plus `1` per active coupled pair). -/
def witnessNPend {k : Fin 3} {q j : ℕ} (w : WitnessV2 k q j) : ℕ :=
  let mode := w.2.2.1
  (univ.filter fun h : Fin q => mode h = SlotModeV2.quiet).card + (activePairSlots w).card

/-- [NEW] Normalizing denominator `w.den : ℚ≥0` of witness `w`. -/
def witnessDen (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) : ℚ≥0 :=
  let o := w.2.1
  let mode := w.2.2.1
  let S := w.2.2.2.1
  let u1 : ℚ≥0 := ((Event.width k - 1 : ℕ) : ℚ≥0)
  let singleFactor : Fin q → ℚ≥0 := fun h =>
    if mode h = SlotModeV2.history then minHistoryMass k j (S h) (o h).toStatus
    else if mode h = SlotModeV2.quiet then u1 * (2 : ℚ≥0) ^ 44
    else if mode h = SlotModeV2.pinned4 then (2 : ℚ≥0) ^ 40
    else 1
  (∏ h : Fin q, singleFactor h) *
    ((u1 * (2 : ℚ≥0) ^ 44 * (2 : ℚ≥0) ^ 40) ^ (activePairSlots w).card)

/-- [NEW] Membership predicate for helper tuples `a : Fin q → Reentry.Core k` supported by `w`. -/
def inWitnessSupport (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j)
    (a : Fin q → Reentry.Core k) : Prop :=
  let mode := w.2.2.1
  let S := w.2.2.2.1
  let pairA := w.2.2.2.2.1
  let pairB := w.2.2.2.2.2
  (∀ h : Fin q, SlotModeV2.isSingle (mode h) = true → a h ∈ S h) ∧
  (∀ m ∈ activePairSlots w, ∃ p₄ : Reentry.Prefix4 k,
    (∀ h₁ : Fin q, mode h₁ = SlotModeV2.pairFst m → a h₁ ∈ pairA m p₄) ∧
    (∀ h₂ : Fin q, mode h₂ = SlotModeV2.pairSnd m → a h₂ ∈ pairB m p₄))

/-- [NEW] Finite support `w.support : Finset (Fin q → Reentry.Core k)` of witness `w`. -/
def witnessSupport (k : Fin 3) {q j : ℕ} (w : WitnessV2 k q j) :
    Finset (Fin q → Reentry.Core k) :=
  @Finset.filter (Fin q → Reentry.Core k) (inWitnessSupport k w) (Classical.decPred _) univ

/-- [NEW] Admissibility predicate `validWitnessV2 k q j s w`. -/
def validWitnessV2 (k : Fin 3) (q j : ℕ) (s : Mix.State) (w : WitnessV2 k q j) : Prop :=
  let z := w.1
  let o := w.2.1
  let g := fun h => (o h).toStatus
  let mode := w.2.2.1
  let S := w.2.2.2.1
  let pairA := w.2.2.2.2.1
  let pairB := w.2.2.2.2.2
  statusToMix j g = s ∧
  (∀ h : Fin q,
    (mode h = SlotModeV2.history →
      g h ≠ .pending ∧ (S h).Nonempty ∧
      Paired.History (Reentry.routeOf k) Prod.fst
        (fromRoute (Reentry.coreWord k z)) (S h) j (minHistoryMass k j (S h) (g h) : ℚ) (g h)) ∧
    (mode h = SlotModeV2.quiet →
      g h = .pending ∧ QuietHistory k z j (S h)) ∧
    (mode h = SlotModeV2.pinned4 →
      4 ≤ j ∧ g h = .pending ∧ ∃ p, Pinned4P k z j p (S h))) ∧
  (∀ m : Fin 4,
    let F₁ := univ.filter fun h : Fin q => mode h = SlotModeV2.pairFst m
    let F₂ := univ.filter fun h : Fin q => mode h = SlotModeV2.pairSnd m
    (F₁ = ∅ ∧ F₂ = ∅) ∨
    (4 ≤ j ∧ ∃ h₁ h₂ : Fin q, h₁ ≠ h₂ ∧ F₁ = {h₁} ∧ F₂ = {h₂} ∧
      g h₁ = .pending ∧ g h₂ = .pending ∧ CoupledPair4 k z j (pairA m) (pairB m)))

/-- [NEW] Normalized physical `Moment.fee` supremum at `(k, q, j, s, r)`. -/
def rawCstPhysV2 (k : Fin 3) (q j : ℕ) (s : Mix.State) (r : ℕ) : ℚ :=
  if j ≤ 11 ∧ r ≤ 48 then
    let W := (univ : Finset (WitnessV2 k q j)).filter (validWitnessV2 k q j s)
    let supVal : ℚ≥0 := W.sup fun w =>
      (rhoNN ^ witnessNPend w) *
        (∑ a ∈ witnessSupport k w, suffixScoreAtV2 k a (Reentry.coreWord k w.1) j r) /
        witnessDen k w
    (2 : ℚ) ^ (40 + 12 * (11 - j)) * (supVal : ℚ)
  else 0

/-- [NEW] Unrounded rational offers `Oexact` (before outer `⌈·⌉` on `payment` and `⌈2^20 * ·⌉` on `it.wt`,
paired item-for-item with the cell's rounded `O : Product.Offers` of `ProductReceipt.lean:32`). -/
structure ExactOffers where
  exactPayment : ℕ → Mix.State → ℚ
  exactItems : ℕ → Mix.State → List Item

/-- [NEW] Backward-recursive helper defining `CstPhysV2` by `rem = 11 - j` (`0 ≤ rem ≤ 11`). -/
def cstPhysV2Aux (k : Fin 3) (q : ℕ) (Oexact : ExactOffers) : ℕ → Mix.State → ℕ → ℚ
  | 0, s, r => rawCstPhysV2 k q 11 s r
  | rem + 1, s, r =>
      let j := 11 - (rem + 1)
      let nextPage : ChainDetailed.Page := fun j' s' r' =>
        if j' = j + 1 then cstPhysV2Aux k q Oexact rem s' r' else 0
      if r ≤ 48 then
        (1 / (2 : ℚ) ^ 68) *
          stepSum nextPage (j + 1) r (Oexact.exactPayment j s) (Oexact.exactItems j s)
      else 0

/-- [NEW] Canonical backward-recursive physical `Moment.fee` lane cost page `CstPhysV2`. -/
def CstPhysV2 (k : Fin 3) (q : ℕ) (Oexact : ExactOffers) : ChainDetailed.Page :=
  fun j s r =>
    if j ≤ 11 then cstPhysV2Aux k q Oexact (11 - j) s r else 0

theorem CstPhysV2_eleven (k : Fin 3) (q : ℕ) (Oexact : ExactOffers) (s : Mix.State) (r : ℕ) :
    CstPhysV2 k q Oexact 11 s r = rawCstPhysV2 k q 11 s r := by
  simp [CstPhysV2, cstPhysV2Aux]

theorem CstPhysV2_step (k : Fin 3) (q : ℕ) (Oexact : ExactOffers)
    {j : ℕ} (hj : j < 11) (s : Mix.State) {r : ℕ} (hr : r ≤ 48) :
    (2 : ℚ) ^ 68 * CstPhysV2 k q Oexact j s r =
      stepSum (CstPhysV2 k q Oexact) (j + 1) r
        (Oexact.exactPayment j s) (Oexact.exactItems j s) := by
  have hj11 : j ≤ 11 := hj.le
  obtain ⟨rem, hrem⟩ : ∃ rem, 11 - j = rem + 1 := ⟨10 - j, by omega⟩
  have hj_eq : 11 - (rem + 1) = j := by omega
  have hrem_eq : 11 - (j + 1) = rem := by omega
  unfold CstPhysV2
  rw [if_pos hj11, hrem, cstPhysV2Aux]
  rw [hj_eq, if_pos hr]
  have hle : j + 1 ≤ 11 := by omega
  unfold stepSum Item.value laneMix
  simp only [if_true, if_pos hle, hrem_eq]
  try ring

#print axioms CstPhysV2_eleven
#print axioms CstPhysV2_step
end
end Uniform2754.ChainDetailed.Product
