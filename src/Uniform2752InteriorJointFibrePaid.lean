import Uniform2752InteriorJointFibreIntervals
import Uniform2752InteriorJointHistoryPrefix
import Uniform2752InteriorJointFlagProjection
import Uniform2752InteriorJointBits

/-! JointFibrePaid2752. Wires `M9` (`concreteEncoder`) -> `M10`
(`concreteGroupMean`) -> fallback-normalized `RecordKey` `Histories` -> `M3`
(`physicalGeometry`) + `M8`'s staged total (`M.total I_roots b ≤ cap`) ->
accepted-column `orderedCount` summation (`pinnedTotalOfStaged`) for `6.2.2.10`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.GuardMask PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites RootElim
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

variable {k : Fin 3} {q : ℕ}

/-- Canonical fallback label `0 : Fin q` when `4 ≤ q`. -/
def fallbackLabel (lo : 4 ≤ q) : Fin q := ⟨0, by omega⟩

/-- Fallback-normalized `Histories` on `RecordKey M I_roots (fallbackLabel lo)`. -/
def fibreHistories {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    (lo : 4 ≤ q) {M : Model ι ρ} {I_roots : Finset ρ}
    (W : Finset (Model.RecordKey M I_roots (fallbackLabel lo)))
    (src : ∀ x ∈ W, x.plan.Sources)
    (base : Model.RecordKey M I_roots (fallbackLabel lo) → ι → ℚ)
    (pos : ∀ x ∈ W, ∀ j, 0 ≤ base x j) :
    M.Histories I_roots (Model.RecordKey M I_roots (fallbackLabel lo)) (Fin q) :=
  Model.RecordKey.histories W src base pos

/-- Inner fiber sum bound combining `meanPaid`, `M3`'s `PhysicalPrefixSpec`
(`physicalGeometry`), and a staged total budget `M.total I_roots b ≤ cap`
(supplied by `M8` / `discountedMass`). -/
theorem fibreSumPaid {ι ρ Ω : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    [Fintype Ω] {M : Model ι ρ} {I_roots : Finset ρ} {H : ρ → ℚ} {P b : ι → ℚ}
    (lo : 4 ≤ q) (D : M.Histories I_roots Ω (Fin q))
    (p : Ω → ι → ℚ) (A : Ω → ℚ) (common cap : ℚ) (nn : 0 ≤ common)
    (off : ∀ x ∉ D.W, A x = 0)
    (price : ∀ x ∈ D.W, A x ≤ common *
      ((∏ s ∈ I_roots, M.κ s ((D.plan x).terms s)) * ∏ y ∈ (D.plan x).present, p x y))
    (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (spec : D.PhysicalPrefixSpec b)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y)
    (budget : M.total I_roots b ≤ cap) :
    ∑ x, A x ≤ common * cap :=
  meanPaid D (fallbackLabel lo) p A common cap nn off price h b0
    (D.physicalGeometry spec) hit budget

/-- Exact cardinality of accepted columns `t : Columns n o` with `accepts o t = 1`. -/
theorem acceptedColumnCard (n : ℕ) (o : Offsets) :
    ((univ : Finset (Columns n o)).filter (fun t => accepts o t = 1)).card =
      orderedCount n o.2 := by
  rw [← sumAccepts n o, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rcases scoreBinary (outerMask t.1) (List.ofFn fun i => (o.2 i, t.2.2 i))
    (orTuple (centerMask t.1) t.2.1) with h0 | h1
  · change accepts o t = 0 at h0
    simp [h0]
  · change accepts o t = 1 at h1
    simp [h1]

/-- Summing a uniform per-accepted-column bound `P` over all accepted columns
gives the `orderedCount`-scaled `pinnedTotal` bound. -/
theorem pinnedTotalBound (S : Source k q) (c : Case) (u : Trace11)
    (I : Finset (Fin q)) (o : Offsets) (P : ℚ)
    (col : ∀ t : Columns (finalState u).2.2.1.val o, accepts o t = 1 →
      (∑ f, startMean k I (forcedDraw S c u (I, o) t f)) ≤ P) :
    pinnedTotal S c u I o ≤ (orderedCount (finalState u).2.2.1.val o.2 : ℚ) * P := by
  unfold pinnedTotal
  calc
    (∑ t ∈ univ.filter (fun t : Columns (finalState u).2.2.1.val o => accepts o t = 1),
      ∑ f, startMean k I (forcedDraw S c u (I, o) t f))
      ≤ ∑ _t ∈ univ.filter (fun t : Columns (finalState u).2.2.1.val o => accepts o t = 1), P :=
        sum_le_sum fun t ht => col t (mem_filter.mp ht).2
    _ = ((univ.filter (fun t : Columns (finalState u).2.2.1.val o => accepts o t = 1)).card : ℚ) * P := by
        rw [sum_const, nsmul_eq_mul]
    _ = (orderedCount (finalState u).2.2.1.val o.2 : ℚ) * P := by
        rw [acceptedColumnCard]

/-- Per-outer-fiber staged payment bundle for `M9 -> M10 -> M11`:
maps `OccurrenceFiber q o v` injectively into a fallback-normalized `RecordKey`
history model `D`, bounds each grouped draw by `M10`'s `wordMean` product,
applies `M3`'s `PhysicalPrefixSpec`, and leaves ONLY `M8`'s staged total
`M.total I_roots b ≤ cap` open. -/
structure FibreStagedModel (k : Fin 3) {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)
    (menu : Finset Arc → ℕ) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
    (v : OuterKey k) where
  ι : Type
  [finι : Fintype ι]
  ρ : Type
  [finρ : Fintype ρ]
  [linρ : LinearOrder ρ]
  M : Model ι ρ
  I_roots : Finset ρ
  H : ρ → ℚ
  P : ι → ℚ
  b : ι → ℚ
  W : Finset (Model.RecordKey M I_roots (fallbackLabel lo))
  src : ∀ x ∈ W, x.plan.Sources
  base : Model.RecordKey M I_roots (fallbackLabel lo) → ι → ℚ
  pos : ∀ x ∈ W, ∀ j, 0 ≤ base x j
  embed : OccurrenceFiber q z.2 v ↪ Model.RecordKey M I_roots (fallbackLabel lo)
  inW : ∀ xf, startMean k z.1
    (groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩) ≠ 0 →
      embed xf ∈ W
  p : Model.RecordKey M I_roots (fallbackLabel lo) → ι → ℚ
  common : ℚ
  cap : ℚ
  nn : 0 ≤ common
  price : ∀ xf, embed xf ∈ W →
    startMean k z.1
      (groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩) ≤
    common * ((∏ s ∈ I_roots, M.κ s ((embed xf).plan.terms s)) *
      ∏ y ∈ (embed xf).plan.present, p (embed xf) y)
  hyp : M.Hyp H P
  b0 : ∀ y, 0 ≤ b y
  prefixSpec : (fibreHistories lo W src base pos).PhysicalPrefixSpec b
  hit : ∀ x ∈ W, ∀ y ∈ x.plan.present,
    0 ≤ p x y ∧ p x y ≤ (src x ‹x ∈ W›).charge y + base x y
  stagedTotal : M.total I_roots b ≤ cap

attribute [instance] FibreStagedModel.finι FibreStagedModel.finρ FibreStagedModel.linρ

/-- Wire `M9` (`concreteEncoder`) -> `M10` (`price`) -> `M11` (`fibreSumPaid`)
for a single accepted column `t`: bounds the full roster sum by
`∑ v : OuterKey k, (F v).common * (F v).cap`. -/
theorem columnBoundOfStaged {lo : 4 ≤ q} {hi : q ≤ 28} {menu : Finset Arc → ℕ}
    {c : Case} {u : Trace11} {z : Finset (Fin q) × Offsets}
    {t : Columns (finalState u).2.2.1.val z.2}
    (F : ∀ v : OuterKey k, FibreStagedModel k lo hi menu c u z t v) :
    (∑ f, startMean k z.1 (forcedDraw (fromTickets k q lo hi menu) c u z t f)) ≤
      ∑ v : OuterKey k, (F v).common * (F v).cap := by
  refine (concreteEncoder k lo hi menu c u z t).sum_le
    (fun v => (F v).common * (F v).cap) fun v => ?_
  let fv := F v
  let D := fibreHistories lo fv.W fv.src fv.base fv.pos
  let A : Model.RecordKey fv.M fv.I_roots (fallbackLabel lo) → ℚ := fun x =>
    if h : ∃ xf, fv.embed xf = x then
      startMean k z.1
        (groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, h.choose⟩)
    else 0
  have hsum : (∑ xf : OccurrenceFiber q z.2 v,
      startMean k z.1
        (groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩)) ≤
      ∑ x : Model.RecordKey fv.M fv.I_roots (fallbackLabel lo), A x := by
    have hImg : (∑ xf : OccurrenceFiber q z.2 v,
        startMean k z.1
          (groupDraw (concreteEnc k q u z.2) (termPiece k lo hi menu c u z t) ⟨v, xf⟩)) =
        ∑ x ∈ univ.image fv.embed, A x := by
      rw [Finset.sum_image (fun _ _ _ _ h => fv.embed.injective h)]
      refine sum_congr rfl fun xf _ => ?_
      have hex : ∃ y, fv.embed y = fv.embed xf := ⟨xf, rfl⟩
      simp only [A, dif_pos hex]
      rw [fv.embed.injective hex.choose_spec]
    rw [hImg]
    refine sum_le_univ_sum_of_nonneg fun x => ?_
    simp only [A]
    split
    · rename_i hex
      unfold startMean atStart restMean avg
      refine div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ =>
        div_nonneg (sum_nonneg fun _ _ => ?_) (by positivity)) (by positivity)) (by positivity)
      unfold groupDraw
      exact sum_nonneg fun j _ => by
        split
        · exact (pieceTotal k lo hi menu c u z t _ _).1 j
        · exact le_rfl
    · exact le_rfl
  refine hsum.trans (fibreSumPaid lo D fv.p A fv.common fv.cap fv.nn ?_ ?_ fv.hyp fv.b0
    fv.prefixSpec ?_ fv.stagedTotal)
  · intro x hx
    simp only [A]
    split
    · rename_i hex
      by_contra hnz
      have hin := fv.inW hex.choose hnz
      rw [hex.choose_spec] at hin
      exact hx hin
    · rfl
  · intro x hx
    simp only [A]
    split
    · rename_i hex
      have hx' : fv.embed hex.choose ∈ fv.W := by rwa [hex.choose_spec]
      simpa only [hex.choose_spec] using fv.price hex.choose hx'
    · refine mul_nonneg fv.nn (mul_nonneg (prod_nonneg fun s _ => fv.hyp.κ0 s _)
        (prod_nonneg fun y hy => (fv.hit x hx y hy).1))
  · intro x hx y hy
    have hhit := fv.hit x hx y hy
    simpa [D, fibreHistories, Model.RecordKey.histories, hx] using hhit

#print axioms fallbackLabel
#print axioms fibreHistories
#print axioms fibreSumPaid
#print axioms acceptedColumnCard
#print axioms pinnedTotalBound
#print axioms columnBoundOfStaged
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
